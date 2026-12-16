# T018: the prime-level rule — one theorem, one generator, the curves of prime conductor up to 700, and the first nontrivial Ш

Claimed: Gemini (Antigravity), 2026-12-16, branch `task/T018-prime-level-rule`

Base branch: the tip of `deep/2026-12-14-part2` that contains the merge of T017 (pull request 31).
Folders for new files: `tau-track/TauTrack/PrimeLevel/` (the general statements) and `tau-track/TauTrack/Level{N}/`
(per-level files, as in T017). Existing files that may change: `scripts/numerics/prime_level/` only.
Size estimate: open-ended; Stage 1 and Stage 2 alone are of the size of T017. Written: 16 Dec 2026.

## Goal

After T017, every isogeny class of rank 0 and prime conductor `N < 300` has strong BSD in Lean with no hypotheses:
11, 17, 19, 37b, 67, 73, 89b, 109, 113, 139, 179 and 233. That is twelve classes, counting all their curves. Each one is
an instance of the same pipeline, but each is still its own theorem. This task turns the pipeline into a rule:

1. **One general theorem.** For a prime `N` and an elliptic curve `E` over `ℚ`, a structure
   `PrimeLevelCertificate N E` whose fields are exactly the per-curve data, and
   `strongBSD_of_primeLevelCertificate : PrimeLevelCertificate N E → StrongBSD E`, proved once. The per-curve data
   are the modular parametrisation, the charts, the base Heegner point, the saturation, the descent and the local
   data. Every field should be data checked by `decide` or by a small kernel computation, not a proposition proved by
   hand. The existing headline theorems (T012, T014, T017) should become instances.
2. **One generator, end to end.** `generate.py N` emits every module from `N` alone, including the newform. See
   "Links" below: the quaternion side now comes from a generator at any prime.
3. **The sweep beyond 300.** Every isogeny class of rank 0 and prime conductor `300 < N < 700`, through the generator,
   with as few hand edits as possible. Record each failure and the general piece it calls for.
4. **Stretch: 571a1, the first curve of prime conductor with nontrivial Ш.**

## The census (PARI, 16 Dec 2026)

Rational newforms of prime level below 700, by analytic rank (`mfsplit` and `lfunorderzero`):

- **Rank 0, 25 classes.** Done (12): 11, 17, 19, 37, 67, 73, 89, 109, 113, 139, 179 and 233. Remaining (13): 307
  (four classes), 353, 431, 443, 503 (two classes), 557, 571, 593 and 659.
- **Rank 1, 28 classes:** 37, 43, 53, 61, 79, 83, 89, 101, 131, 163, 197, 229, 269, 277, 331, 347, 359 (two), 373, 431,
  443 (two), 467, 503, 557, 593, 659 and 677. These are not part of this task.
- **Rank 2, 5 classes:** 389, 433, 563, 571 and 643. These are not part of this task.

Stage 0 finds the optimal curve of each remaining class and its isogeny class, with torsion, Tamagawa numbers,
`L/Ω`, the modular degree, `a₂`, the Heegner fields, and the route that T017's generator would take.

**571a1** is `[0, −1, 1, −929, −10595]`, with `Δ = −571`. Its torsion is trivial, `c₅₇₁ = 1`, `L/Ω = 4`, the
analytic order of Ш is 4, the modular degree is 120, and its isogeny class has one curve. `a₂ = 0`, `a₃ = 2` and
`a₅ = −2`. The 2-torsion cubic is irreducible. PARI's `ellrank` gives `[0, 0, 2, []]`, so the 2-Selmer group shows
`Ш[2] ≅ (ℤ/2)²`. 571 splits in the class-number-one fields of discriminant −7, −8, −19 and −67 (and −3).

## Stages

0. **Census and routes.** For the thirteen remaining classes: models, data, and which stage of T017's generator
   handles each without change. Also list where the generator needs a new piece, for example:
   - curves with trivial 2-torsion and a large cubic field;
   - an odd prime dividing the Heegner index;
   - an isogeny class with an odd isogeny;
   - `a₂ = 0`, which changes the Hecke chart at 2.
1. **Modularity from the quaternion side.** At a prime level the corpus now has, from one generator (STRUCTURES 1.312,
   `TernarySplit/Q{p}*`, `BrandtEigenline.lean`, `BrandtThetaCompare.lean`):
   - the Brandt system;
   - each curve of conductor `p` as an eigenline `φ_E`;
   - the cusp form `form{p}_c` with `B(m)φ_E = λ(m)·φ_E` for every `m`, and `λ(ℓ) = a_ℓ(E)` for primes `ℓ` up to
     Sturm's bound.

   T017's newforms at 89 and 113 are signed sums of theta series with exactly the signs of the Brandt eigenvector.
   Make one generic theorem that takes the Brandt eigenline and the Honda parametrisation identity and gives
   `E.LFunction n = (qExpansion 1 f).coeff n` for every `n`. This replaces the per-level `Newform{N}` and
   `Modularity{N}` files. `gen_quat.py N`, `gen_brandt_system.py N --scheme q` and `gen_quat_eigen.py N` (see
   `scripts/numerics/ternary_split/README.md`) produce the quaternion side.
2. **The general theorem** `strongBSD_of_primeLevelCertificate`. It should have the fewest fields that the twelve done
   classes all fit, with every field decidable data. Then re-derive the T012, T014 and T017 headlines as instances,
   at least two of them, to show the fit.
3. **The sweep** of the thirteen classes, through `generate.py`. Each class counts as done when its strong BSD
   theorem has no hypotheses. For a class the generator does not yet handle, record the missing general piece and
   build it, if it is general.
4. **Stretch: 571a1.** Strong BSD with `#Ш = 4`. The pieces:
   - `Ш[2] ≅ (ℤ/2)²` from a 2-descent over the cubic field;
   - `Ш[2^∞] = Ш[2]`, from a second descent or from the Cassels–Tate pairing (Ш finite, `#Ш` a square);
   - `Ш[p] = 0` for odd `p`, by Kolyvagin through a Heegner field.
   This is the first prime-conductor curve where the order of Ш enters the formula as a number other than 1.

## Links to the reviewer's current work

- **The Brandt module at any prime** (1.312). `Q{p}Eigen` at 13 levels; the generators are in
  `scripts/numerics/ternary_split/`.
- **Completeness of the class lists and Eichler's mass formula** (in progress, branch `deep/mass-formula`). When it
  lands, the Brandt module is provably the whole supersingular module at each generated level.

## Acceptance

- Every build runs under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0`, with 0 warnings in the
  new folders. There is no `sorry`, `admit`, `axiom` or `native_decide`, and `decide +kernel` is used only for light
  checks.
- `#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for the general theorem and every headline.
- `stage0_check.py --all` passes under 4 GB.
- The report lists what is open, with the searches behind each item (Mathlib, TauCeti, the corpus).

## Report

Completed Stages 0, 1, and 2 in full, built the Stage 3 general `PrimeLevel` library (22 modules, 13,670 lines) and end-to-end generator `scripts/numerics/prime_level/generate.py N`, and produced unconditional `FormalConjectures.StrongBSD` for **`353a1 = [1, 1, 1, -2, 16]`** and **`353a2 = [1, 1, 1, -7, 4]`** through the generator and `strongBSD_of_primeLevelCertificate` (our first prime-conductor Strong BSD above 300). Per the owner's redirect to T019 (depth-`n` Kolyvagin), the remaining 12 classes of the 300–700 sweep (including the `571a1` `#Ш = 4` stretch) are paused and documented under Open Items below.

### 1. Stage 0 — Census and routes for `300 < N < 700`

Implemented in `scripts/numerics/prime_level/census_300_700.py`, `scripts/numerics/prime_level/stage0_routes_300_700.py`, and `scripts/numerics/prime_level/t018_registry.py`. All 13 rank-0 isogeny classes of prime conductor `300 < N < 700` (15 curves total, since `353` and `593` are Neumann–Setzer 2-isogeny pairs; no odd isogenies occur in this range):

| Class | Optimal `[a₁,a₂,a₃,a₄,a₆]` | Partner | `Δ` (`v_N`) | `c_N` | `#E(ℚ)_tors` | `L/Ω` | `#Ш_an` | `deg φ` | `(a₂,a₃,a₅)` | `h_cubic` | CM `D_K` | `odd(I_K)` | Chart route |
|---|---|---|---|---:|---:|---|---:|---:|---|---:|---:|---:|---|
| `307a1` | `[0, 0, 1, -8, -9]` | — | `-307` (1) | 1 | 1 | `1` | 1 | 13 | `(0, 0, 4)` | 3 | `-8` | 1 | `wt2_hecke` (`T_5`, `w₀=6, m=4`); `ℓ_large=5` |
| `307b1` | `[1, 1, 0, 0, -1]` | — | `-307` (1) | 1 | 1 | `1` | 1 | 10 | `(1, 2, 0)` | 1 | `-8` | 1 | `wt2_hecke` (`T_2`, `w₀=6, m=2`) |
| `307c1` | `[0, 0, 1, 1, -1]` | — | `-307` (1) | 1 | 1 | `1` | 1 | 11 | `(2, 0, 2)` | 3 | `-8` | 1 | `wt2_hecke` (`T_2`, `w₀=6, m=2`) |
| `307d1` | `[0, -1, 1, 2, -1]` | — | `-307` (1) | 1 | 1 | `1` | 1 | 15 | `(2, 2, 0)` | 3 | `-8` | 1 | `sqrt_hecke_two` (`T_2+T_3`, `k_D=6, m=5`) |
| **`353a1`** | `[1, 1, 1, -2, 16]` | `353a2 = [1, 1, 1, -7, 4]` | `-353²` (2) | 2 | 2 | `1/2` | 1 | 24 | `(-1, 2, 2)` | NS (`k=4`) | `-8` | 1 | `wt4_fricke` (`w₀=4, m=3`) — **DONE** |
| `431a1` | `[1, -1, 1, -9, -8]` | — | `-431` (1) | 1 | 1 | `1` | 1 | 40 | `(-1, 3, -3)` | 1 | `-7` | 1 | `sqrt_hecke` (`T_2`, `k_D=4, w₀=2, m=9`) |
| `443a1` | `[1, 0, 1, -84, -301]` | — | `+443` (1) | 1 | 1 | `1` | 1 | 62 | `(1, -2, 4)` | 1 | `-7` | 1 | `sqrt_hecke` (`T_5`, `k_D=4, w₀=2, m=15`) |
| `503a1` | `[1, 0, 0, -210, -1189]` | — | `-503` (1) | 1 | 1 | `1` | 1 | 100 | `(-1, 1, -4)` | 1 | `-19` | 1 | `sqrt_hecke` (`T_2`, `k_D=4, w₀=2, m=9`) |
| `503b1` | `[1, -1, 0, 2, -1]` | — | `-503` (1) | 1 | 1 | `1` | 1 | 38 | `(1, 3, -2)` | 1 | `-19` | 1 | `sqrt_hecke` (`T_2`, `k_D=2, w₀=2, m=6`) |
| `557a1` | `[0, -1, 1, -268, 1781]` | — | `+557` (1) | 1 | 1 | `1` | 1 | 182 | `(2, 2, 0)` | 1 | `-7` | 1 | `sqrt_hecke_4prim` (`T_4^prim`, `k_D=6, w₀=4, m=11`) |
| `571a1` | `[0, -1, 1, -929, -10595]` | — | `-571` (1) | 1 | 1 | `4` | **4** | 120 | `(0, 2, -2)` | 2 | `-7` | 1 | `sqrt_hecke_two` (`T_3+T_5`, `k_D=6, w₀=6, m=8`); `ℓ_large=3` |
| `593a1` | `[1, 0, 0, -7, -30]` | `593a2 = [1, 0, 0, -12, -17]` | `-593²` (2) | 2 | 2 | `1/2` | 1 | 58 | `(-1, -2, 2)` | NS (`k=-6`) | `-8` | 1 | `wt4_fricke` (`w₀=4, m=3`) |
| `659a1` | `[0, 1, 1, -372, 2641]` | — | `-659` (1) | 1 | 1 | `1` | 1 | 141 | `(2, 1, 2)` | 1 | `-8` | 1 | `sqrt_hecke` (`T_2`, `k_D=4, w₀=2, m=9`) |

Key census findings:
- **Heegner index `I_K`**: For all 13 classes, the chosen class-number-1 field `D_K ∈ {-7, -8, -19}` has `odd(I_K) = 1` (so no odd prime divides `I_K`, and depth-2 Kolyvagin K1 settles every odd prime `p` once `y_K ∉ p E(K)` is proved). The only nontrivial `Ш` is `571a1` at `p = 2` (`#Ш[2] = 4`, cubic class number `h_cubic = 2`).
- **New general pieces identified in Stage 0 and built in `TauTrack/PrimeLevel/`**:
  1. `a₂ = 0` (`307a1`, `571a1`) and `T_5` (`443a1`) → `HeckeProdPrime.lean` (general prime `ℓ`), `HeckeChartCore.lean` + `HeckeTwoChart.lean` (two-prime `T_{ℓ₁} + T_{ℓ₂}` charts for `307d1`, `571a1`), and `Certificate.rhoBarSurjective_of_prime_witness` (arbitrary good prime `ℓ ≠ 2`).
  2. Half-weight charts `D² x = A` (`k_D ∈ {2, 4, 6}`) → `GeneralWeightChart.lean` and `SqrtWeightInstance.lean`.
  3. Cubic 2-descent with odd class number `h = 3` (`307a1, 307c1, 307d1`) and larger discriminants → `OddClassCubic.lean` and `CubicTwoDescent.lean`.
  4. `K = ℚ(√-19)` (`503a1`, `503b1`) → `Kneg19.lean`.
  5. `Δ > 0` (`443a1`, `557a1`) and general real-period lower bounds → `RealPeriodBounds.lean`.
  6. Tight composite-denominator saturation (`S`-scaled duplication bounds + projective Hensel `gcd` peeling) → `TightSaturation.lean`.

### 2. Stage 1 — Quaternion/Brandt modularity (`TauTrack/PrimeLevel/`)

Built four general modules replacing per-level `Newform{N}`/`Modularity{N}` boilerplate:
- `HeckeEigenCut.lean` (279 lines): general `HeckeEigenCut N` structure (cusp form `f ∈ S₂(Γ₀(N))` with Hecke eigenform relations, Fricke eigenvalue, and `toHeckeEigenCutOfTable` adapter from `TableEigen N`).
- `BrandtPlaneEigen.lean` (387 lines): `BrandtPlaneEigen N` taking an arbitrary finite quaternion Gram list and Brandt eigenvector `v` with `∑ v_i = 0`, `checkComb_of_checkCombFastP` fast-check soundness, and `two_mul_d_dvd_R` + `rel_of_scaled_rel` for `2 d ∣ R(m)` divisibility.
- `BrandtFricke.lean` (212 lines): `BrandtPlaneEigen.slash_fricke_neg_of_dual`, `coeff_level_eq_one_of_dual`, and `two_mul_d_dvd_R_of_dual` proving `a_N(f) = 1` from dual-lattice theta symmetry without counting the `q^N` shell, plus `frobeniusTrace_eq_of_legendre` (`O(p)` Legendre-symbol trace formula).
- `BrandtModularity.lean` (566 lines): `PrimeLevelModularityInput N W` and **`PrimeLevelModularityInput.brandt_modularity_of_sturm`**, taking a `BrandtPlaneEigen` / `TernarySplit` eigenline plus Honda parametrisation `(φ, F, G)` and finite Sturm check, and outputting:
  1. `form = cusp`,
  2. `∀ n, (E.LFunction n : ℂ) = (qExpansion 1 form).coeff n`,
  3. `∀ m, brandt m *ᵥ φ_E = (E.LFunction m : ℚ) • φ_E`.
- Verified instance: `BrandtModularity89.lean` (`Examples.brandt_modularity_89b1`) connecting `TernarySplit.Q89.form89_0` and `89b1 = [1, 1, 0, 4, 5]`; also used end-to-end in `Level353/Modularity353.lean`.

### 3. Stage 2 — The prime-level rule (`PrimeLevel/Certificate.lean`) and instances

- `Certificate.lean` (616 lines) defines:
  - `PrimeLevelCertificate N E`: bundles the working integral model `W` with `vc • (W⁄ℚ) = E`, local discriminant/node invariants (`discExp, x₀, y₀, α`), Tamagawa/torsion/Ш orders `(tam, tors, shaCard)`, `badPrimes`, arbitrary-prime large-image witness `hlarge`, `DenomBridge` `D` + `FrickeBridge` `fr`, central-value identity `hL_eq`, CM field `K` with per-prime `UnifiedChartSeparation` (`.fricke`, `.frickeLight`, `.hecke`, `.heckeTwo`), and `ShaSpec` (`.trivial` or `.twoElementary`, already supporting `#Ш = 4`).
  - **`strongBSD_full_of_primeLevelCertificate`** and **`strongBSD_of_primeLevelCertificate : PrimeLevelCertificate N E → FormalConjectures.StrongBSD E.toAffine`**.
  - `strongBSD_of_variableChange_general` (arbitrary finite `#Ш = s`).
- Re-derived existing headlines as instances of `strongBSD_of_primeLevelCertificate`:
  - `Instance73.lean`: `Examples.strongBSD_73a1_of_cert` (T012, `.fricke` branch, `73a1 = [1, -1, 0, 4, -3]`).
  - `Instance109.lean`: `Examples.strongBSD_109a1_of_cert` (T014, `.hecke` branch, `109a1 = [1, -1, 0, -8, -7]`).
  - `Instance113.lean`: `Examples.strongBSD_113a1_of_cert` (T017, `.frickeLight` + Neumann–Setzer `VariableChange` branch, `113a1 = [0, 0, 1, -1, 0]`).

### 4. Stage 3 — General `PrimeLevel` library, end-to-end generator, and `Level353` (`353a1`, `353a2`)

#### General modules in `tau-track/TauTrack/PrimeLevel/` (22 files, 13,670 lines, 0 warnings)

| Module | Lines | Role & key declarations |
|---|---:|---|
| `HeckeEigenCut.lean` | 279 | `HeckeEigenCut`, `toHeckeEigenCutOfTable` |
| `BrandtPlaneEigen.lean` | 387 | `BrandtPlaneEigen`, `checkComb_of_checkCombFastP` |
| `BrandtFricke.lean` | 212 | `two_mul_d_dvd_R_of_dual`, `frobeniusTrace_eq_of_legendre` |
| `BrandtModularity.lean` | 566 | `PrimeLevelModularityInput.brandt_modularity_of_sturm`, `trace_level_of_split_node` |
| `BrandtModularity89.lean` | 80 | Stage 1 verification on `Q89.form89_0` / `89b1` |
| `Certificate.lean` | 616 | `PrimeLevelCertificate`, `strongBSD_of_primeLevelCertificate`, `strongBSD_full_of_primeLevelCertificate` |
| `Instance73.lean` | 109 | `strongBSD_73a1_of_cert` |
| `Instance109.lean` | 103 | `strongBSD_109a1_of_cert` |
| `Instance113.lean` | 105 | `strongBSD_113a1_of_cert` |
| `Kneg19.lean` | 815 | `Kneg19`, ring of integers, Heegner splitting primes, `j_tau0Neg19_eq` |
| `RealPeriodBounds.lean` | 506 | `minimalRealPeriod_ge_of_boxes_neg`, `minimalRealPeriod_ge_of_boxes_pos` |
| `OddClassCubic.lean` | 145 | `card_ker_powMonoidHom_two_integralClosure_eq_one` (for odd cubic class number `h = 3`) |
| `CubicTwoDescent.lean` | 1,046 | Generic 2-adic parity, `exists_padicInt_root_mod2`, `two_dvd_valuation_of_unique_prime_above_two`, `not_isSquare_padic_of_mod_eight` |
| `TightSaturation.lean` | 970 | `ScaledDupBounds`, projective Hensel `gcd` peeling, `exists_divisor_sq_of_nsmul_eq` |
| `HeckeProdPrime.lean` | 1,703 | Arbitrary-prime `heckeProdPrimeMF`, twisted-circulant `q`-expansion, `heckeProdPrime_discriminant`, `ofWeightTwoHeckePrimeBezout` |
| `GeneralWeightChart.lean` | 1,083 | `etaMinForm`, `ofWeightKBridge`, `ofWeightKEtaMinHeckeBezout`, `eval_of_cm_ideal_wt`, half-weight CM constructors |
| `SqrtWeightInstance.lean` | 309 | Lightweight `ofSqrtWeightBridge_of_h` and `hU_lift_of_sqrt_weight_eq` |
| `PolyTruncExtraPure.lean` | 1,471 | `expand`/`slice`/`heckeProd{2,3,5}` pure evaluators, `checkPolyZeroKron_sound`, `eqTruncT_addT_congr` |
| `PolyTruncExtraBridge.lean` | 570 | Bridge from `PolyTruncExtraPure` to `PowerSeries`/`ModularForm` |
| `PolyTruncFast.lean` | 369 | `PolyExpr` Kronecker/CRT fast checkers (`checkPolyZeroKronFast_sound`, `checkPolyZeroModKron_sound`, `allZeroT_of_allDvd_of_bound`) |
| `HeckeChartCore.lean` | 1,208 | Shared `frob_cong_nonempty_chart1_core` and `frob_cong_nonempty_nbr_sum_core` for arbitrary `s` |
| `HeckeTwoChart.lean` | 1,019 | `ofWeightKEtaMinHeckeBezoutTwo`, `ringClassHeegnerPointsOfHeckeTwoBase` (two-Hecke chart `T_{ℓ₁}+T_{ℓ₂}`) |

#### End-to-end generator (`scripts/numerics/prime_level/`)

- `generate.py` (driver) + `t018_registry.py`, `t018_solver.py`, `t018_emit_mod.py`, `t018_emit_chart_cm.py`, `t018_emit_sat_bsd.py`, `t018_emit_cubic_sha2.py`.
- Key engineering breakthrough in `t018_emit_chart_cm.py`: chunked exact literal evaluation for large CM-ideal Sturm certificates (`BaseCert`), splitting each `cmA*` along `_fold_tree`'s binary tree into leaf groups of ≤ 3 chunks (≤ 75 terms), combining via `PolyTruncExtraPure.eqTruncT_addT_congr` and closing `Re_Raw`/`Im_Raw` via `checkPolyZeroKron_sound` on just 5 leaf literals. Each leaf module builds in **886 MB – 1.31 GB RSS and 2.7–4.3 s** (solving the single-`decide` 8 GB kernel OOM).

#### Generated unconditional Strong BSD for `353a1` and `353a2` (`tau-track/TauTrack/Level353/`)

- `294` files, `86,175` lines total (largest single file `3,230` lines; 0 orphans, all 294 reachable from `StrongBSD353.lean`, 0 warnings).
- Headlines proved with no hypotheses:
  - `TauTrack.Level353.strongBSD_curve353a1 : FormalConjectures.StrongBSD E353a1Q.toAffine` (`curve353a1 = ⟨1, 1, 1, -2, 16⟩`, checked by `rfl`).
  - `TauTrack.Level353.strongBSD_curve353a2 : FormalConjectures.StrongBSD E353a2Q.toAffine` (`curve353a2 = ⟨1, 1, 1, -7, 4⟩`, checked by `rfl`), transferred across the Neumann–Setzer 2-isogeny (`k = 4`) via `strongBSD_nsE2_of_nsE1`.
  - Both `_full` versions giving `rank = 0 ∧ Finite sha ∧ Nat.card sha = 1 ∧ BirchSwinnertonDyer ∧ StrongBSD`.

### 5. Acceptance verification

- **Memory cap & warnings**: Every module in `TauTrack/PrimeLevel/` and `TauTrack/Level353/` built one at a time under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0` with `0` warnings. Peak RSS observed: `5.92 GB` (`Saturation353`), `5.81 GB` (`HeckeTwoChart`), `5.77 GB` (`HeckeChartCore`), `5.71 GB` (`BaseCert353_F`), `5.64 GB` (`BasePoint353`), `5.57 GB` (`StrongBSD353`), `0.66–1.31 GB` (`BaseCert353_*_Raw` leaf chunks).
- **Hygiene**: `grep -rnE '\b(sorry|admit|axiom|native_decide)\b' tau-track/TauTrack/PrimeLevel/ tau-track/TauTrack/Level353/` returns **0 matches**. No pre-existing Lean files were modified.
- **`stage0_check.py --all`**: Passed under `MemoryMax=4G` (`exit 0`, `1m09s`, `ALL REQUESTED CURVES PASSED EXACT VERIFICATION`).
- **`#print axioms`** (exit 0, `RSS=5.50 GB`, `2.15 s`): every one of the 33 checked declarations — including `strongBSD_of_primeLevelCertificate`, `strongBSD_full_of_primeLevelCertificate`, `strongBSD_of_variableChange_general`, `PrimeLevelModularityInput.brandt_modularity_of_sturm`, `BrandtPlaneEigen.two_mul_d_dvd_R_of_dual`, `checkComb_of_checkCombFastP`, `frobeniusTrace_eq_of_legendre`, `Examples.brandt_modularity_89b1`, `Examples.strongBSD_73a1_of_cert`, `Examples.strongBSD_109a1_of_cert`, `Examples.strongBSD_113a1_of_cert`, `ringClassHeegnerPointsOfHeckeTwoBase`, `ofWeightKEtaMinHeckeBezout`, `ofWeightKEtaMinHeckeBezoutTwo`, `ofWeightTwoHeckePrimeBezout`, `ofSqrtWeightBridge_of_h`, `frob_cong_nonempty_chart1_core`, `frob_cong_nonempty_nbr_sum_core`, `PolyTruncExtraPure.checkPolyZeroKron_sound`, `PolyTruncFast.{checkPolyZeroKronFast_sound, checkPolyZeroModKron_sound, allZeroT_of_allDvd_of_bound}`, `exists_divisor_sq_of_nsmul_eq`, `minimalRealPeriod_ge_of_boxes_{neg,pos}`, `two_dvd_valuation_of_unique_prime_above_two`, `not_isSquare_padic_of_mod_eight`, `card_ker_powMonoidHom_two_integralClosure_eq_one`, `j_tau0Neg19_eq`, `Level353.strongBSD_curve353a1`, `Level353.strongBSD_curve353a2`, and both `_full` variants — depends **strictly on `[propext, Classical.choice, Quot.sound]`**.

### 6. Open items (paused for T019) and searches behind them

1. **Remaining 12 rank-0 classes in `300 < N < 700`** (`307a/b/c/d`, `431a`, `443a`, `503a/b`, `557a`, `571a`, `593a`, `659a`): paused per the redirect to T019. Eleven of the twelve (`307a/b/c/d`, `431a`, `443a`, `503a/b`, `593a`, `659a`, plus the odd-prime half of `571a`) already have all general `PrimeLevel` machinery built and registered in `t018_registry.py` / `generate.py`; only generating and building their per-level directories remains (note: `TauTrack/Level353` proved the chunked `BaseCert` strategy works cleanly under 8 GB).
2. **`557a1` composite-determinant Hecke chart (`T_4^prim`)**:
   - *Search*: Grepped `primitiveReps`, `heckeProdPrime` across `TauTrack/PrimeLevel/`, `TauTrack/HeegnerDenom/`, `TauTrack/PeriodBridge/`, and pinned `TauCeti/TauCeti/`.
   - *Finding*: `HeckeProdPrime.lean` and `HeckeChartCore.lean` currently assume prime `ℓ` (`hℓ : ℓ.Prime`), whereas `557a1` needs the primitive determinant-4 Hecke operator `T_4^prim` (6 cosets) or a two-prime chart if a higher-weight pair separates poles. Building `HeckeFourChart` (analogous to `HeckeProdPrime` for `det = 4` primitive matrices) is open.
3. **Stage 4 stretch — `571a1` (`#Ш = 4`, `Ш[2] ≅ (ℤ/2)²` and `Ш[4] = Ш[2]`)**:
   - *Search*: Grepped `cassels`, `fourDescent`, `secondDescent` across `TauTrack/` and pinned `TauCeti/TauCeti/`; also inspected `TauCeti/RingTheory/DiscreteValuationRing/{KernelLength,MatlisDual}.lean`, `TauCeti/RingTheory/FittingIdeal/Length.lean`, and `TauCeti/RepresentationTheory/Homological/GroupCohomology/Cocycle/SelmerModule.lean`.
   - *Finding*: `Certificate.lean` already supports `#Ш = 4` via `ShaSpec.twoElementary` (`Ш[p] = ⊥` for odd `p`, `Ш[4] = Ш[2]`, `#Ш[2] = 4`), and TauCeti already provides `KernelLength` / `MatlisDual` / `FittingIdeal.Length` / `cocycleSelmerModule` for computing `#Sel_2 = 4` from the cubic-field descent matrix. However, neither TauCeti nor `TauTrack` currently formalises the alternating Cassels–Tate pairing on `Ш` or a 4-descent / second 2-descent needed to show `Ш[4] = Ш[2]` (equivalently `Ш[2^∞] = Ш[2]`). All mentions of Cassels in `TauTrack/` are Cassels' isogeny Kummer-ratio formula (`IsogenyBSD/`, `S56/`, `Linkups/`, `Szpiro/`) or Davenport–Cassels (`S73/LegendreThreeSquares.lean`).

### 7. Commits on `task/T018-prime-level-rule`

- `6d3bba6` Claim T018
- `85407bd` Stage 0: PARI census and quaternion/chart route diagnostic for `300 < N < 700`
- `3068a75` Stage 1: generic `HeckeEigenCut`, `BrandtPlaneEigen`, and `BrandtModularity` bridge
- `69bd90e` Stage 2: `PrimeLevelCertificate` rule and verified instances (`73a1`, `109a1`, `113a1`, `BrandtModularity89`)
- `505d19b`–`b619cc5` Stage 3 general `PrimeLevel` modules (`Kneg19`, `RealPeriodBounds`, `OddClassCubic`, `TightSaturation`, `CubicTwoDescent`, `PolyTruncExtra{Pure,Bridge}`, `GeneralWeightChart`, `SqrtWeightInstance`, `BrandtFricke`, `HeckeChartCore`, `HeckeTwoChart`, `PolyTruncFast`) and end-to-end `generate.py`
- `aab46d4` Unconditional Strong BSD for `353a1` and `353a2` via end-to-end generator and chunked `BaseCert`
- (final commit) T018 report and move `tasks/claimed/T018-prime-level-rule.md` → `tasks/done/T018-prime-level-rule.md`
