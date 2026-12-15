# T014: Hecke charts for Heegner points, and strong BSD for 67a1 and 109a1

Claimed: Gemini (Antigravity), 2026-12-15, branch `task/T014-hecke-charts-67-109`

Base branch: `deep/2026-12-14-part2`, at its tip when you start (after T012). Folders for new files:
`tau-track/TauTrack/HeegnerDenom/` (general) and `tau-track/TauTrack/Level67/`, `tau-track/TauTrack/Level109/`.
Existing files that may change: `tau-track/TauTrack/Kolyvagin/Main.lean`, only to generalise (S3) as in Stage 2. Every
existing statement and name must be kept, and the old structure must be derived from the new one. Size estimate:
6,000–9,000 lines after T012. Written: 15 Dec 2026. Queued after T012.

## Goal

T011 and T012 build Heegner points through a Fricke chart, which needs `T₀ = φ(0) ≠ O`. At 67a1 and 109a1, `T₀ = O`:
`w_N` maps the pole fibre to itself. STRUCTURES 1.300 proposes Hecke charts instead. The proved identity
`PeriodBridge.sum_param_primitiveReps_of_heckeT` (T011) gives `Σ_{A ∈ primitiveReps ℓ} φ(A·τ) = a_ℓ·φ(τ)`. So
whenever `c` reduces to a zero of `d` modulo `w`, `a_ℓ·φ(c)` is read from the `ℓ + 1` Hecke neighbours, provided they
reduce well. This task proves the construction in general, and with it strong BSD for 67a1 and 109a1 with no
hypotheses. Together with the Fricke chart, it aims at one theorem for every rank-0 optimal curve of prime level.

## The data (PARI, 15 Dec 2026; T011 report, stretch notes)

| | 67a1 | 109a1 |
|---|---|---|
| model | `[0, 1, 1, −12, −21]` | `[1, −1, 0, −8, −7]` |
| `Δ` | `−67` | `−109` |
| torsion, `c_N`, `L(E, 1)/Ω` | trivial, 1, 1 | trivial, 1, 1 |
| modular degree | 5 | 4 |
| split class-number-one `K` | `−7, −8, −11, −43` | `−7, −43` |
| `a₂, a₃, a₅, a₇` | `2, −2, 2, −2` | `1, 0, 3, 2` |

Pole fibres (T012's report, §2.4; exact checks in `scripts/numerics/level73_check.py`). Every non-cuspidal pole is a
CM point:

| | 67a1 | 109a1 |
|---|---|---|
| non-cuspidal poles | `P₋₆₇` (fixed by `w₆₇`; `j = −5280³`) and `P₋₂₈,±` (`j = 255³`) | `P₋₁₆,±` (`j = 66³`) |
| denominator | `D₆₇(j) = (j + 147197952000)(j − 16581375)` | `D₁₀₉(j) = j − 287496` |
| `ℓ` separating (resultant `≠ 0`) | 2, 3, 5 | 2, 3 (not 5: `5` is a norm from `ℤ[2i]`) |
| `a₂, a₃, a₅` | `2, −2, 2` | `1, 0, 3` |

So `ℓ = 2` serves every `p` at 109 (`a₂ = 1`), and every odd `p` at 67 (`a₂ = 2`). At 67, `p = 2` comes from
descent, or from `ℓ = 3` or `ℓ = 5`, though `a₃ = −2` and `a₅ = 2` are even too. Why `P₋₆₇` is a pole: it is fixed by
`w₆₇` and `T₀ = O`, so `2φ(P₋₆₇) = 0`, and `E(ℚ)[2] = 0`. Stage 2 is settled (see target 2): (S3) is used only
modulo `p`.

## Target statements

1. **Hecke–Bézout** (general). A certificate `HeckeBezout ℓ` for a `DenomBridge N W` with `d = D(j)` (or `D(t)`):
   - `U, V ∈ ℚ[X]` and `m ≠ 0` with `U·D + V·R = m`, where `R(X) = Res_Y(Φ_ℓ(X, Y), D(Y))`;
   - the identity `R(j(τ)) = κ·∏_{A ∈ primitiveReps ℓ} D(j(A·τ))` on `ℍ`, from the Kronecker factorisation of `Φ_ℓ(j(τ), Y)` already in the corpus.
   - Consequence: at every CM point `c` and every prime `w` outside a finite set, either `d(c)` is a `w`-unit or every `d(A·c)` is.
2. **(S3) with a multiplier** (general, `Kolyvagin/`). The reviewer traced the use of (S3) on 15 Dec 2026.
   - (S3) `frob_cong` has one consumer, `restrictedHeegnerSystem_sing` (`Kolyvagin/Main.lean`, ~line 1106). It lifts (S3) by group-ring linearity and discharges the hypothesis `hfrob_cong` of `HeegnerSystem.locAt_not_mem_unramifiedAt` (`Kolyvagin/HeegnerSingular.lean:680`).
   - There the equation is used once. It gives `m'•Fr(red P₀) − a'•red P₀ = 0`, and `exists_nsmul_eq_of_quadFrob_combo` (`Kolyvagin/FiniteSingular.lean:479`) turns that into `red P₀ ∈ p·C(𝔽_{w²})`. So (S3) is used only modulo `p`.
   - State (S3ₖ): `k • red(γ • y_s) = k • Fr(red(proj γ • y_{s \ q}))`, with `(k : ZMod p) ≠ 0`. Carry `k` through the linearity lift, and through `hfrob_cong` as `k • red(D'_F) = k • Fr(red P₀)`.
   - Then `k•(m'•Fr(red P₀) − a'•red P₀) = 0`. Apply the lemma to `k • red P₀` (Frobenius is additive) to get `k • red P₀ = p • Y`. Bézout `uk + vp = 1` then gives `red P₀ = p • (u•Y + v•red P₀)`.
   - Keep every existing statement: (S3) is the case `k = 1`. Expected size: a few hundred lines.
3. **The Frobenius congruence in a Hecke chart** (general).
   - Hecke correspondences commute with reduction modulo `w ∤ ℓN`.
   - So the neighbours of `c_{nq}` reduce to the Frobenius images of the neighbours of `c_n`, and T011's coordinatewise argument applies to each neighbour in the good chart.
   - This yields `ringClassHeegnerPointsOfHeckeBase`: for each `p` there is a finite excluded set, with `ℓ` chosen so that `p ∤ a_ℓ`. Two values of `ℓ` with coprime `a_ℓ` cover every `p`.
4. **Instances.**
   - Modularity at 67 and 109.
   - `DenomBridge 67 E67Q` and `DenomBridge 109 E109Q`; `L(E, 1)/Ω = 1` (1.290).
   - Exact `y_K` and saturation.
   - `Ш[2]`: 2-descent, `m = 1`.
   - `strongBSD_curve67a1` and `strongBSD_curve109a1`, with no hypotheses.

## Stages

0. Start from the table above. Complete it with `U`, `V`, `m` for `ℓ = 2`, the weights of `A` and `C`, the eta unit (the uniform lemma of T012: `(n, d) = (11, 2)` at 67 and `(9, 1)` at 109), and `y_K`.
1. Hecke–Bézout (target 1).
2. (S3ₖ) (target 2). This decides whether the route stands; report early if it does not.
3. The Frobenius congruence in a Hecke chart (target 3).
4. 109a1 (`a₂ = 1`, so a single `ℓ = 2` serves every `p`), then 67a1 (`a₂ = 2` serves odd `p`; `p = 2` comes from descent).

Stretch: a packaging theorem. At prime level, given certified data and, for each pole fibre, a separating `w_N` or `T_ℓ`, conclude strong BSD.

## What exists

- `HeegnerDenom/` (T011): `DenomBridge`, `FrickeBezout`, `ofPolyJLinear` (expansion of `Φ_N` around `(j₀, j₀)`), `FrobCongDenom.lean`, `SystemDenom.lean`, `HeegnerValues.lean` (the Hecke identity, line 668).
- `Kolyvagin/Main.lean`: `RingClassHeegnerPoints`, (S3) `frob_cong` (line 639), and the linearity lift of (S3) (line 972).
- The roots of `Φ_q` and Hecke orbits: `ModularPolynomialKronecker`, `HeegnerBridge/Roots`, `BaseOne/HeckeOrbitOne`.
- T012's modularity-at-prime-level pipeline.

## Acceptance

- Each new module builds under the 8G cap of `tasks/README.md`, exit 0, no warnings.
- If `Kolyvagin/Main.lean` changes, every module downstream of it rebuilds.
- `#print axioms` = `[propext, Classical.choice, Quot.sound]` for: the Hecke–Bézout constructor, (S3ₖ) and its acceptance by Kolyvagin, `ringClassHeegnerPointsOfHeckeBase`, `strongBSD_curve67a1`, `strongBSD_curve109a1`.
- No `sorry`, `admit`, `axiom` or `native_decide`. `decide +kernel` is allowed only for light finite checks.

## Report

In this file, as for T011. Then open a pull request against `deep/2026-12-14-part2`.

---

## Report

Completed on branch `task/T014-hecke-charts-67-109` (base `8279bfc` on `deep/2026-12-14-part2`). All targets (Stages 0–4) and the unified packaging stretch goal (`HeegnerDenom/HeckePackaging.lean`) are proved unconditionally with zero `sorry`, `admit`, `axiom`, or `native_decide`, zero compiler warnings in all new and modified files, strictly `[propext, Classical.choice, Quot.sound]` across all 23 audited declarations, and every single module (all 69 new modules, `Kolyvagin/Main.lean`, and all 177 transitive downstream dependents of `Kolyvagin/Main.lean`) built cleanly under the 8G `systemd-run` cap (`MemoryMax=8G`, `MemorySwapMax=0`).

### 1. Headline statements and `#print axioms` audit

All 23 audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`:

| Declaration | Module | Summary |
|---|---|---|
| `TauTrack.HeegnerDenom.DenomBridge.HeckeBezout.ofPolyJ` | `HeegnerDenom/HeckeBezout.lean` | Polynomial-in-`j` Hecke–Bézout constructor from `U·D + V·R_ℓ(D) = m` (`m ≠ 0`) |
| `TauTrack.HeegnerDenom.DenomBridge.HeckeBezout.ofPolyJCoprime` | `HeegnerDenom/HeckeBezout.lean` | Coprime-polynomial Hecke–Bézout constructor from `IsCoprime D (heckeResultant ℓ D)` |
| `TauTrack.HeegnerDenom.aeval_j_heckeResultant` | `HeegnerDenom/HeckeBezout.lean` | Kronecker factorisation `R_ℓ(D)(j(τ)) = ∏_{A ∈ primitiveReps ℓ} D(j(A • τ))` on `ℍ` |
| `TauTrack.HeegnerDenom.modularPoly_two_eq` | `HeegnerDenom/PhiTwo.lean` | Explicit certified formula for `Φ₂(X, Y)` (matched to `modularPoly 2`) |
| `TauTrack.Kolyvagin.RingClassHeegnerPointsMul.toRingClassHeegnerPoints` | `Kolyvagin/Main.lean` | Scaling `y_s ↦ k • y_s` turns an `(S3ₖ)` system for `yK` into an `(S3)` system for `k • yK` |
| `TauTrack.Kolyvagin.RingClassHeegnerPointsMul.ofOne` | `Kolyvagin/Main.lean` | Derives `RingClassHeegnerPoints` as the `k = 1` case of `RingClassHeegnerPointsMul` |
| `TauTrack.Kolyvagin.RingClassHeegnerPoints.toMulOne` | `Kolyvagin/Main.lean` | Embeds `RingClassHeegnerPoints` into `RingClassHeegnerPointsMul` at `k = 1` |
| `TauTrack.Kolyvagin.kolyvagin_selmer_eq_span_of_local_mul` | `Kolyvagin/Main.lean` | Kolyvagin Selmer bound over `K` from `(S3ₖ)` with `(k : ZMod p) ≠ 0` |
| `TauTrack.Kolyvagin.kolyvagin_over_rat_of_sign_neg_one_of_local_mul` | `Kolyvagin/Main.lean` | Descent to `ℚ` (`ε = −1`, rank 0 and `Ш[p] = 0`) from `(S3ₖ)` with `(k : ZMod p) ≠ 0` |
| `TauTrack.HeegnerDenom.ringClassHeegnerPointsOfHeckeBase` | `HeegnerDenom/SystemHecke.lean` | Automatic `RingClassHeegnerPointsMul` constructor with finite `heckeBadPrimes`, no `FrickeBezout` |
| `TauTrack.HeegnerDenom.exists_ringClassHeegnerPointsMul_of_two_hecke` | `HeegnerDenom/SystemHecke.lean` | Two coprime Hecke eigenvalues `IsCoprime a_{ℓ₁} a_{ℓ₂}` cover every prime `p` |
| `TauTrack.HeegnerDenom.DenomBridge.ofA_of_T0_zero` | `HeegnerDenom/BridgeOfA.lean` | Builds `DenomBridge N W` from `A = x · d²` alone when `fr.T₀ = 0` (deriving `C = y · d³` by Riemann's removable singularity theorem and cusp rationality at `0` from `T₀ = O`) |
| `TauTrack.HeegnerDenom.strongBSD_of_prime_level_chart_separation` | `HeegnerDenom/HeckePackaging.lean` | Unified prime-level packaging theorem accepting per-prime Fricke (`w_N`) or Hecke (`T_ℓ`) separation |
| `TauTrack.HeegnerDenom.strongBSD_of_prime_level_hecke_trivial_torsion` | `HeegnerDenom/HeckePackaging.lean` | Prime-level Hecke packaging specialisation for `Δ = −N`, `T₀ = O`, trivial torsion, single separating `T_ℓ` |
| `TauTrack.Level109.strongBSD_curve109a1` | `Level109/StrongBSD109.lean` | Unconditional `FormalConjectures.StrongBSD E109Q.toAffine` for `109a1 = [1, −1, 0, −8, −7]` |
| `TauTrack.Level109.sha_E109Q_eq_bot` | `Level109/StrongBSD109.lean` | Unconditional `E109Q.sha = ⊥` |
| `TauTrack.Level67.strongBSD_curve67a1` | `Level67/StrongBSD67.lean` | Unconditional `FormalConjectures.StrongBSD E67Q.toAffine` for `67a1 = [0, 1, 1, −12, −21]` |
| `TauTrack.Level67.strongBSD_curve67a1_full` | `Level67/StrongBSD67.lean` | Combined `rank = 0 ∧ Ш = ⊥ ∧ BirchSwinnertonDyer ∧ StrongBSD` for `67a1` |
| `TauTrack.Level67.sha_E67Q_eq_bot` | `Level67/StrongBSD67.lean` | Unconditional `E67Q.sha = ⊥` |
| `TauTrack.Level67.birchSwinnertonDyer_E67Q` | `Level67/StrongBSD67.lean` | Unconditional `E67Q.BirchSwinnertonDyer` |
| `TauTrack.Level67.heckeBezout67` | `Level67/Instance67.lean` | Certified `denom67.HeckeBezout 2` (`a₂ = 2`, degree-5 `U`, degree-1 `V`, `m ≠ 0`) |
| `TauTrack.Level67.denom67` | `Level67/Instance67.lean` | Certified `DenomBridge 67 E67Q` (`d₆₇ = (j + 147197952000)(j − 16581375)`) |
| `TauTrack.Level67.sha_torsionBy_two_E67Q` | `Level67/ShaTwo67.lean` | Unconditional `Ш(67a1)[2] = 0` via cubic-field 2-descent over `Cubic268` |

### 2. Stage 0 data table and exact numerics (`scripts/numerics/hecke_charts_67_109.py`)

`scripts/numerics/hecke_charts_67_109.py` exits `0` under the 4G cap (`~/Math/.venv/bin/python -I`, `ALL T014 STAGE 0 EXACT CHECKS PASSED`).

| Datum | `109a1 = [1, −1, 0, −8, −7]` | `67a1 = [0, 1, 1, −12, −21]` |
|---|---|---|
| `Δ`, `c₄`, `c_N`, `#E(ℚ)_tors` | `−109`, `393`, `1`, `1` | `−67`, `592`, `1`, `1` |
| Split `I₁` node `(x₀, y₀)` & slope `α` | `(61, 24)`, `α = 13` | `(54, 33)`, `α = 30` |
| Torsion check primes (`#E(𝔽_q)`) | `#E(𝔽₃) = 4`, `#E(𝔽₅) = 3` (`gcd = 1`) | `#E(𝔽₅) = 4`, `#E(𝔽₁₇) = 15` (`gcd = 1`) |
| `a₂, a₃, a₅, a₇` | `1, 0, 3, 2` | `2, −2, 2, −2` |
| 2-division cubic (`disc`, `h`, unit) | `x³ + x − 4` (`−436`, `h = 1`, `η = t² − 5t + 5`) | `x³ − x² − 3x + 5` (`−268`, `h = 1`, `η = β + 2`) |
| Uniform eta unit `(n, d)`, `t_N · t_N'` | `(9, 1)`, `t₁₀₉ = (η/η₁₀₉)²`, `t·t' = 109` | `(11, 2)`, `t₆₇ = (η/η₆₇)⁴`, `t·t' = 67² = 4489` |
| Non-cuspidal poles & `D(j)` | `P_{-16, ±}` (`j = 66³ = 287496`); `D₁₀₉(j) = j − 287496` | `P_{-67}` (`j = −5280³`), `P_{-28, ±}` (`j = 255³`); `D₆₇(j) = (j + 147197952000)(j − 16581375)` |
| Separating Hecke prime `ℓ`, `a_ℓ` | `ℓ = 2`, `a₂ = 1` (serves all primes) | `ℓ = 2`, `a₂ = 2` (serves all odd primes; `p = 2` by descent) |
| Hecke–Bézout `U, V, m` at `ℓ = 2` | `U = X² − 82226030472 X − 23504934848735304`, `V = 1`, `m = 6757562018980885750848` | `deg U = 5`, `deg V = 1` (`V = 5936579534279521 X + 873852349331059427437718625`), `m = 393667163107722624685716682786730533867575267141073260162323613729944019755859375000000000000` |
| Quaternion lattices & newform `f_N` | 9 lattices (`Lattices109`); `f₁₀₉ = (θ₂ + θ₈)/2 + θ₃ − 2θ₅`; `TableEigen` (`S = 19`, `M = 324`, Sturm 18) | 6 lattices (`Lattices67`); `f₆₇ = (−2θ₁ + θ₃ + θ₅)/4`; `TableEigen` (`S = 12`, `M = 121`, Sturm 11) |
| Eichler–Shimura `(F, G)` & Weierstrass rel | Weight 2 `(F₁₀₉, G₁₀₉)`; wt-12 `4h² = φ²FI` (Sturm 110) | Weight 4 `(F₆₇, G₆₇)`; wt-20 `16h² = φ²FI` (Sturm 113) |
| Minimal weight of `A = x·D(j)²` (and `C`) | Minimal wt `36` (`η⁷⁰η₁₀₉²`, Sturm 330); `C` wt `48` (not needed via `ofA_of_T0_zero`). Certified `F₁₀₉·M_A` in wt **38** (Sturm **348**, `Cert109_MA`) | Minimal wt `54` (`η¹⁰⁶η₆₇²`, Sturm 306); `C` wt `78` (not needed via `ofA_of_T0_zero`). Certified `F₆₇·M_A` in wt **58** (Sturm **328**, `Cert67_MA`) |
| CM base field `K`, `τ₁`, `j(τ₁)`, `t_N(τ₁)` | `ℚ(√−7)`, `τ₁ = (−159 + √−7)/218`, `j = −3375`, `t₁₀₉(τ₁) = −9 + 2√−7` | `ℚ(√−2)`, `τ₁ = (−20 + √−2)/67`, `j = 8000`, `t₆₇(τ₁) = −31 + 42√−2` |
| Algebraic CM pin certificates | wt-24 `Y`-rel (Sturm 220) + wt-32 `E₄`-rel (Sturm 293) (`BaseCert109`) | wt-44 `Y`-rel (Sturm 249) + wt-44 `E₄`-rel (Sturm 249) (`BaseCert67`) |
| Exact `y_K ∈ E(K)` | `(0, √−7)` (`conj(y_K) = −y_K`) | `(−5/2, −1/2 + √−2/4)` (`conj(y_K) = −y_K`) |
| Minimal quadratic twist & generator | `Emin109 = [1, −1, 0, −401, 3198]` (`Δ = −7⁶·109`), `G = (2, 48)`, `2G = (51/4, −99/8)` | `Emin67 = [0, 1, 0, −49, 117]` (`Δ = −2⁶·67`), `G = (4, 1)`, `2G = (13/4, 13/8)` |

*Engineering note*: constructing `denom109` and `denom67` through `DenomBridge.ofA_of_T0_zero` eliminated the high-weight `C = y · D(j)³` Sturm certificates (weights 48 and 78) completely, halving certificate size and memory footprint at both levels.

### 3. General theorems: exact hypotheses (proofs vs. finite checks)

#### 3.1 `HeckeBezout.ofPolyJ` & `ofPolyJCoprime` (`HeegnerDenom/HeckeBezout.lean`)
* **Proof hypotheses**:
  * `hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps ℓ, D.base.param (A • τ) = a_ℓ • D.base.param τ` (discharged uniformly from `PeriodBridge.sum_param_primitiveReps_of_heckeT`);
  * `hd_eq : ∀ τ : ℍ, D.d τ = Polynomial.aeval (j τ) P`.
* **Finite / algebraic data (`norm_num` / `decide` / `ring` over `ℚ[X]`)**:
  * `hℓ : ℓ.Prime`, `hℓN : ¬ ℓ ∣ N`, `a_ℓ : ℤ`, `P : ℚ[X]`;
  * `U, V : ℚ[X]`, `m : ℚ`, `hm : m ≠ 0`, and `huv : U * P + V * heckeResultant ℓ P = C m` (or `IsCoprime P (heckeResultant ℓ P)` for `ofPolyJCoprime`).
* **Conclusion**: `D.HeckeBezout ℓ`, giving the pointwise dichotomy `d(τ) ≠ 0 ∨ ∀ A, d(A • τ) ≠ 0` and ultrametric dichotomy `v(d) = 1 ∨ ∀ A, v(d_A) = 1`.
* **Companion explicit polynomial**: `PhiTwo.modularPoly_two_eq` certifies `modularPoly 2 = phiTwo` once and for all (0 per-level checks), reducing `heckeResultant 2` on linear/split factors directly to polynomial arithmetic via `heckeResultant_X_sub_C` and `heckeResultant_mul`.

#### 3.2 `(S3ₖ)` in `Kolyvagin/Main.lean` (`+261` lines, strictly additive)
* `RingClassHeegnerPointsMul` replaces `(S3)` with `(S3ₖ)`: `k • red(γ • y_s) = k • Fr(red(proj γ • y_{s \ q}))`.
* **Proof strategy**: `toRingClassHeegnerPoints` scales `y_s ↦ k • y_s` (using equivariance of reduction, Frobenius, Galois, trace, and conjugation — zero edits to any existing Kolyvagin proof), producing a genuine `RingClassHeegnerPoints` for `k • yK`; `nsmul_ne_zsmul_of_zmod_ne_zero` transfers `(h5)` from `yK` to `k • yK` via Bézout `uk + vp = 1` whenever `(k : ZMod p) ≠ 0`.
* `RingClassHeegnerPointsMul.ofOne` recovers `RingClassHeegnerPoints` at `k = 1`; all pre-existing definitions and theorem statements in `Kolyvagin/Main.lean` remain byte-for-byte unchanged.
* **Exact hypotheses of `kolyvagin_over_rat_of_sign_neg_one_of_local_mul`**: identical to `kolyvagin_over_rat_of_sign_neg_one_of_local` plus `(k : ℤ)`, the finite modular check `hk : (k : ZMod p) ≠ 0`, and `pts : RingClassHeegnerPointsMul ... (-1) k yK`.

#### 3.3 `ringClassHeegnerPointsOfHeckeBase` & `exists_ringClassHeegnerPointsMul_of_two_hecke` (`HeegnerDenom/SystemHecke.lean`)
* **Supporting modules**:
  * `HeckeOrbitGeneral.lean` (Hecke–CM orbit commutation for arbitrary primes `ℓ ∤ N`);
  * `HeckeNonvanishing.lean` (global `dVal ≠ 0` for all conductors whose class number exceeds `deg(heckePolyJ)`);
  * `BaseOneCoord.lean` (`HeckeBaseOne` — `FrickeBezout`-free and `ℓ`-independent — plus conductor-1 Frobenius congruence);
  * `RedFunctoriality.lean` & `FrobCongPair.lean` (functoriality of elliptic reduction and coordinatewise Frobenius congruence on arbitrary good-chart pairs);
  * `FrobCongHecke.lean` (`frob_cong_hecke_nonempty` and `frob_cong_hecke_singleton`, lifting the coordinatewise congruence through the good Hecke neighbours when `v(d(c)) < 1`).
* **Proof hypotheses of `ringClassHeegnerPointsOfHeckeBase`**:
  * `hb : D.HeckeBezout ℓ`, `base : HeckeBaseOne D fr K hK`, `σ₀ : K →ₐ[ℚ] SeparableClosure ℚ`;
  * `hgood₀ : ∀ v ∉ B₀, HasGoodReductionAt W v`;
  * `hHecke`: Eichler–Shimura Hecke relation `∑_{A ∈ primitiveReps q} φ(A • τ) = a_q • φ(τ)` at every Kolyvagin place `q ∉ heckeBadPrimes`.
* **Finite data**: `B₀` (with `hB₀ : B₀.Finite` proving `finite_heckeBadPrimes`), `N.Prime`, and inside `HeckeBaseOne.ofPolyJ`, the base CM value `j₀ ∈ K` with `P(j₀) ≠ 0`. No `AwayInt` witness and no `FrickeBezout` certificate are required.
* **Two-prime cover (`exists_ringClassHeegnerPointsMul_of_two_hecke`)**: given two `HeckeBezout` certificates `hb₁, hb₂` with finite `IsCoprime hb₁.a_ℓ hb₂.a_ℓ`, produces for *every* prime `p` a finite `B₁`, multiplier `k` with `(k : ZMod p) ≠ 0`, and `RingClassHeegnerPointsMul`.

#### 3.4 `DenomBridge.ofA_of_T0_zero` (`HeegnerDenom/BridgeOfA.lean`)
* **Proof hypotheses**: `base : PeriodBridge N W`, `fr : base.FrickeRelation (-1)`, `hT₀ : fr.T₀ = 0`, `hd : IsGamma0Fn N ℚ d`, holomorphicity / `Γ₀(N)`-invariance / cusp meromorphicity & `ℚ`-rationality of `A` at `∞` only, eventual nonvanishing `d τ ≠ 0` and `d (w_N τ) ≠ 0` at `∞`, dense open agreement `(℘(Φ(z)) − b₂/12) d(z)² = A(z)` on `U`, and cusp meromorphicity & `ℚ`-rationality at `∞` of a raw `q`-series proxy `C₀` matching `℘'(Φ(τ)) d(τ)³` near `∞`.
* **Conclusion**: complete `DenomBridge N W` — `C = y · d³` is constructed globally via Riemann's removable singularity theorem and both cusp meromorphicity/rationality conditions at `0` follow automatically from `T₀ = O` and `fr`.

#### 3.5 `strongBSD_of_prime_level_chart_separation` & `strongBSD_of_prime_level_hecke_trivial_torsion` (`HeegnerDenom/HeckePackaging.lean`)
* **Finite data (`decide` / `norm_num`)**:
  * `W : WeierstrassCurve ℤ` (`[(W.baseChange ℚ).IsElliptic]`), prime `N ≠ 2`, `0 < m` (or `m = 1`, `W.Δ = -N` in `_trivial_torsion`);
  * `hΔ : W.Δ.natAbs = N ^ m`, `hcop : IsCoprime W.c₄ W.Δ`;
  * `ha2 : ∀ {p}, p.Prime → ¬ p ∣ 2 * m → ((W.baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3`;
  * Split `I_m` node `(x₀, y₀, α : ℤ)` modulo `N` (`heq`, `hdy`, `hdx`, `hα_dvd`);
  * In `_trivial_torsion`: `hT₀ : fr.T₀ = 0` and `ha_odd : ∀ {p}, p.Prime → p ≠ 2 → (hb.a_ℓ : ZMod p) ≠ 0`.
* **Proof hypotheses**:
  * `htam : tamagawaProduct = m`, `htors : #E(ℚ)_tors = m`;
  * `D : DenomBridge N E`, `fr : D.base.FrickeRelation (-1)`, Hecke eigenform & trace modularity (`hhecke`, `htraces`);
  * `hL_eq : L(f, 1) = Ω / m` (discharged in `_trivial_torsion` from coarse `0 < L(f, 1).re < 2 Ω` via `T₀ = O`);
  * Small-prime `Ш`: `hsha_small` for `p ∣ 2m` (`hsha2 : Ш[2] = ⊥` in `_trivial_torsion`);
  * Per-prime `ChartSeparation D fr hK p` (either `.fricke bez base h5` or `.hecke hb base ha h5`) for every prime `p ∤ 2m`.
* **Conclusion**: `Module.finrank ℤ E.toAffine.Point = 0 ∧ E.sha = ⊥ ∧ E.BirchSwinnertonDyer ∧ FormalConjectures.StrongBSD E.toAffine`.

### 4. Module inventory, commits, line counts, and capped builds

Every module was built individually under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 lake build TauTrack.<Module>`, exiting `0` with `0` warnings and `0` swaps.

| Group / Module | Stage | Commit(s) | Files | Lines | Notes / Peak RSS |
|---|---|---|---:|---:|---|
| `scripts/numerics/hecke_charts_67_109.py` | 0 | `fac6a57` | 1 | 296 | 4G cap, exit 0, all 5 exact checks PASS |
| `HeegnerDenom/HeckeBezout.lean` | 1 | `a60d853` | 1 | 282 | `ofPolyJ`, `ofPolyJCoprime`, `aeval_j_heckeResultant` (≤ 5.8 GB) |
| `HeegnerDenom/PhiTwo.lean` | 1 | `147514f` | 1 | 746 | Certified `Φ₂(X, Y)` (≤ 5.8 GB) |
| `Kolyvagin/Main.lean` *(modified, additive only)* | 2 | `2a9d56e` | 1 | +261 | `RingClassHeegnerPointsMul` (`(S3ₖ)`), `ofOne`, `*_of_local_mul` (5.6 GB) |
| `HeegnerDenom/HeckeOrbitGeneral.lean` | 3 | `d72c746` | 1 | 666 | General prime Hecke–CM orbit commutation |
| `HeegnerDenom/HeckeNonvanishing.lean` | 3 | `6d52ee7` | 1 | 231 | Global `dVal ≠ 0` at large conductors |
| `HeegnerDenom/BaseOneCoord.lean` | 3 | `e42a34a` | 1 | 912 | `HeckeBaseOne` & conductor-1 Frobenius congruence |
| `HeegnerDenom/{RedFunctoriality,FrobCongPair}.lean` | 3 | `efd9f9d` | 2 | 990 | Reduction functoriality & good-chart pair Frobenius congruence |
| `HeegnerDenom/FrobCongHecke.lean` | 3 | `5c985ed` | 1 | 1,018 | General Hecke-chart Frobenius congruence |
| `HeegnerDenom/SystemHecke.lean` | 3 | `8ba1faf` | 1 | 975 | `ringClassHeegnerPointsOfHeckeBase`, two-prime cover |
| `HeegnerDenom/{BridgeOfA,HeckePackaging}.lean` | 3 / Stretch | `6b9ca2c` | 2 | 1,027 | `DenomBridge.ofA_of_T0_zero`, unified `ChartSeparation` packaging |
| `HeegnerDenom/{BoxSlicePure,BoxSliceBridge,DeltaFormN,SingularModuli,SplitNeg7}.lean` | 4A (shared) | `e97660f`, `b3efbd1` | 5 | 1,058 | Zero-import Kronecker arithmetic, `Δ`/`Δ_N` lifts, `j` singular moduli, `7`-split helper |
| `Level109/{Lattices109,Theta109,Newform109,X0OneHundredNine,Modularity109,Bridge109,Cubic436,ShaTwo109}.lean` | 4A | `e97660f` | 8 | 4,071 | Modularity, period bridge, `L/Ω < 2`, `Ш(109a1)[2] = 0` (≤ 6.2 GB) |
| `Level109/{Theta109_0..8_Raw,Theta109_Facts_Raw}.lean` | 4A | `e97660f` | 10 | 2,575 | Zero-import level-109 lattice theta certificates (≤ 1.6 GB each) |
| `Level109/{Cert109_Eta,Cert109_MA,BaseCert109,Instance109,BasePoint109,Saturation109,StrongBSD109}.lean` | 4A | `b3efbd1` | 7 | 3,025 | Wt-38 `M_A`, CM pin, `denom109`, `heckeBezout109`, `(h5)`, `strongBSD_curve109a1` (≤ 6.0 GB) |
| `Level109/{Cert109_Eta_Raw,Cert109_MA_Raw,BaseCert109_Raw}.lean` | 4A | `b3efbd1` | 3 | 952 | Zero-import Kronecker certificates (≤ 1.6 GB each) |
| `Level67/{Lattices67,Theta67,Newform67,X0SixtySeven,Modularity67,Bridge67,Cubic268,ShaTwo67}.lean` | 4B | `af7bdf5` | 8 | 3,528 | Modularity, period bridge, `L/Ω < 2`, `Ш(67a1)[2] = 0` (`ShaTwo67`: 13.9s, 5.16 GB) |
| `Level67/{Theta67_0..5_Raw,Theta67_Facts_Raw}.lean` | 4B | `af7bdf5` | 7 | 2,083 | Zero-import level-67 lattice theta certificates (≤ 1.6 GB each) |
| `Level67/{Cert67_Eta,Cert67_MA,BaseCert67}.lean` | 4B | `0310f1b` | 3 | 1,374 | Wt-58 `M_A` (8.7s, 4.94 GB), wt-44 CM pins (8.7s, 4.96 GB), eta (22.0s, 5.45 GB) |
| `Level67/{Cert67_Eta_Raw,Cert67_MA_Raw,BaseCert67_Raw}.lean` | 4B | `0310f1b` | 3 | 1,123 | Zero-import Kronecker certificates (`Cert67_MA_Raw`: 7.1s, 1.57 GB) |
| `Level67/{Instance67,BasePoint67,Saturation67,StrongBSD67}.lean` | 4B | `fcd79de` | 4 | 2,121 | `denom67`/`heckeBezout67` (9.8s, 5.61 GB), `yK67` (12.3s, 5.89 GB), `(h5)` (12.2s, 5.76 GB), `strongBSD_curve67a1` (10.9s, 5.67 GB) |
| **Total added** | | | **70** (+1 mod) | **29,314** (29,018 Lean + 296 Py) | **0 warnings** |

### 5. Downstream rebuild of `Kolyvagin/Main.lean` and hygiene verification

* **Downstream rebuild**: `TauTrack.Kolyvagin.Main` has **177** transitive downstream modules in `TauTrack/` (covering all 23 leaf targets: `BSDBridge.All`, `Bridge37b.StrongBSD`, `CongruentDescent.{Iskra,ParityFive,RootNumber,ShaFamilies,WeakBSDFamiliesPQ}`, `GrossZagier.SiegelMetaplecticBSD37b`, `HeegnerDenom.{Check37bPoly,StrongBSD37b}`, `Index11.ShaInertFields`, `IsogenyBSD.Conductor11_17_19`, `Level67.StrongBSD67`, `Level73.StrongBSD73`, `Level109.StrongBSD109`, `Linkups.{CentralValues,HeegnerLargeDiscr}`, `PeriodBridge.GenusOne`, `TwistFamily.{Deriv17,Deriv19,Generator17,ShaTwo17,ShaTwo19,TwistSum}`).
  * 79 modules were built fresh during T014 after `2a9d56e`; all remaining **98** stale downstream modules (plus 5 unbuilt `CongruentDescent` ancestors = 103 modules total) were rebuilt sequentially in topological order, one module per 8G `systemd-run` scope (`MemoryMax=8G`, `MemorySwapMax=0`): **103/103 exited `0`** in 15m40s.
* **Hygiene & scope check**:
  * `git diff --name-status 8279bfc`: only `tau-track/TauTrack/Kolyvagin/Main.lean` modified (`+261` lines, strictly additive), 69 new files in `TauTrack/{HeegnerDenom,Level109,Level67}/`, `scripts/numerics/hecke_charts_67_109.py`, and `tasks/open/T014-hecke-charts-67-109.md` → `tasks/claimed/T014-hecke-charts-67-109.md`. Zero overlap with subsequent commits on `origin/deep/2026-12-14-part2`.
  * `grep -nE '\b(sorry|admit|axiom|native_decide)\b'` across all 70 new and modified Lean files: **0 matches**.
  * `scripts/numerics/hecke_charts_67_109.py` under 4G cap (`~/Math/.venv/bin/python -I`): exit `0` (`ALL T014 STAGE 0 EXACT CHECKS PASSED`).
