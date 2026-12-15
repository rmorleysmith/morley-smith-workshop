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
