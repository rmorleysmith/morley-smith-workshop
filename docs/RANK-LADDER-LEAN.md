# The rank ladder in Lean: one rule for the order of vanishing in quadratic twist families

Written 17 Dec 2026. This document records the Lean statements of `tau-track/TauTrack/RankLadder/`, which state the
rule of STRUCTURES 1.323 as general theorems and re-derive the corpus's rungs 0 to 3 through them
(`docs/RANK-LADDER.md`).

## 1. The setting and the rule

- `f ∈ S₂(Γ₀(N))` has root number `+1`: `f(−1/(Nz)) = −N z² f(z)` (`HasRootNumber f N 1`), and `L(f, 1) ≠ 0`.
- `D < 0` is a fundamental discriminant prime to `N`, `K = ℚ(√D)`, `F = f ⊗ χ_D ∈ S₂(Γ₁(N D²))` (`twistChiD`).
- The parity bit is `π_D = [χ_D(N) = 1]` (`parityBit`). For `N` prime it is `[N splits in K]`
  (`parityBit_eq_zero_iff_isPrime`, by Tau Ceti's decomposition law).
- The amplitude `t_D` is the Gross amplitude `Σ ψᵢ eᵢ(D)` when `N` is inert, and the Heegner trace `y_D` modulo
  torsion when `N` splits.

**The rule** (`Analytic.analyticOrderAt_twist_eq_parity_add_two_mul`):

  `ord_{s=1} L(f ⊗ χ_D, s) = π_D + 2·[t_D = 0]`,

given Gross's formula (inert) or the Gross–Zagier formula in the direction that applies (split), and, when the
amplitude vanishes, the series certificate `Σ aₘ K_{π_D+2}(m x) ≠ 0`, `x = 2π/√(N D²)`.

## 2. Files and theorems

### `RankLadder/Parity.lean`: root numbers

- `HasRootNumber F N ε`: `F(−1/(Nz)) = −ε N z² F(z)`, for any arithmetic `Γ` and `F ∈ S₂(Γ)`.
- `frickeCompletedL_two_sub`: Hecke's functional equation `Λ_N(2 − s) = ε Λ_N(s)` for `ε = ±1`.
- `iteratedDeriv_frickeCompletedL_one_eq_zero`: `Λ_N^{(j)}(1) = 0` when `(−1)^j ≠ ε`.
- `neg_one_pow_analyticOrderNatAt_L`: `(−1)^{ord_{s=1} L(F, s)} = ε` when the order is finite (Tau Ceti's
  reflection lemma).
- `le_analyticOrderAt_L_succ`: if the order is at least `m` and `(−1)^m ≠ ε`, it is at least `m + 1`.
- `twistChiD_hasRootNumber`: **Birch's lemma**: `f ⊗ χ_D` has root number `w(f)·χ_D(−N)` at level `N D²`.
- `chi_neg_eq_neg_one_pow_parityBit`: `χ_D(−N) = (−1)^{π_D}` for `D < 0`.
- `analyticOrderNatAt_twist_mod_two`: `ord_{s=1} L(f ⊗ χ_D, s) ≡ π_D (mod 2)`.
- `L_twist_one_eq_zero_of_parityBit`, `odd_analyticOrderNatAt_twist_of_split`,
  `even_analyticOrderNatAt_twist_of_inert`: `N` split gives `L(f ⊗ χ_D, 1) = 0` and odd order; `N` inert gives
  even order.
- `two_le_analyticOrderAt_twist_of_inert`, `three_le_analyticOrderAt_twist_of_split`: one vanishing of the right
  parity raises the order by two.

### `RankLadder/Deriv.lean`: every derivative

For `F ∈ S₂(Γ)` with real coefficients `|aₘ| ≤ C m²` and `K_k(y) = ∫₁^∞ log^k t · e^{−yt} dt` (`Kk`; `Kk 1 = J`,
`Kk 2 = K`, `Kk 3 = K3` of the corpus):

- `iteratedDeriv_mellin_psi`: `Λ_N^{(j)}(s) = ∫₀^∞ t^{s−1} log^j t · ψ(t) dt` for every `j` and `s`.
- `iteratedDeriv_frickeCompletedL_one`: `Λ_N^{(j)}(1) = (1 + (−1)^j ε) ∫₁^∞ log^j t · ψ(t) dt`.
- `integral_logPow_smul_psi`: `∫₁^∞ log^j t · ψ(t) dt = Σ aₘ K_j(m x)`, using `K_j(m y) ≤ e^{−(m−1)y} K_j(y)`.
- `iteratedDeriv_L_eq_series`: for root number `(−1)^k` and order at least `k`,
  **`L^{(k)}(F, 1) = 2x Σ aₘ K_k(m x)`**.
- `analyticOrderAt_L_eq_of_series`: the order is exactly `k` when the series does not vanish.
- `le_analyticOrderAt_of_ladder`, `analyticOrderAt_L_eq_ladder`: **the rung-`j` rule**. For root number `(−1)^p`
  with `p ≤ 1`, if `L^{(p+2i)}(F, 1) = 0` for every `i < j` and `Σ aₘ K_{p+2j}(m x) ≠ 0`, then
  `ord_{s=1} L(F, s) = p + 2j`.

These statements contain the corpus's cases `k = 1` (`TwistFamily/DerivSeries.lean`), `k = 2`
(`RankTwoTwist/SecondDeriv.lean`) and `k = 3` (`RankThree/ThirdDeriv.lean`).

### `RankLadder/Analytic.lean`: the amplitudes

- `GrossInertDatum`: Gross's formula `√|D| L(f, 1) L(F, 1) = 2π² ⟨f, f⟩ t²/q` with `q ≠ 0`.
  `GrossInertDatum.ofGrossFormula` builds it from the inputs of `GrossPrime.gross_formula`.
  - `analyticOrderAt_eq_zero`: `t ≠ 0` gives order `0`.
  - `L_twist_eq_zero`, `two_le_analyticOrderAt`: `t = 0` gives `L(F, 1) = 0`, hence order at least `2`.
  - `analyticOrderAt_eq_two`: with `Σ aₘ K₂(m x) ≠ 0`, the order is `2`.
- `HeegnerDatum`: the curve `W` of `f`, a period bridge `B`, a residue `β` with `β² ≡ D (mod 4N)` and a Heegner
  system `Q`. `IsTorsion` means that the Heegner trace `Σᵢ B.param(τ_{Qᵢ})` has finite order.
  - `analyticOrderAt_eq_one`: a trace of infinite order gives order `1`, given `GrossZagierNonTorsion B`.
  - `deriv_L_twist_eq_zero`, `three_le_analyticOrderAt`: a torsion trace gives `L′(F, 1) = 0`, hence order at
    least `3`, given `RankThree.GrossZagier B`.
  - `analyticOrderAt_eq_three`: with `Σ aₘ K₃(m x) ≠ 0`, the order is `3`.
- `Amplitude = GrossInertDatum ⊕ HeegnerDatum`, with `parity`, `vanishes`, `ampBit` and `ClassicalInput`.
- `analyticOrderAt_twist_eq_parity_add_two_mul`: **the rule**.

### `RankLadder/Rule.lean`: curves

- `weakBSD_of_twist_of_analyticOrderAt`: for `E/ℚ` with `aₙ(E) = χ_D(n) aₙ(f)`, weak BSD follows from
  `ord_{s=1} L(f ⊗ χ_D, s) = rank E(ℚ)`.
- `weakBSD_of_rankOneTwist`: the rank-one rule for every `D`. The corpus's `TwistFamily.weakBSD_of_twist` is the
  case `D = −8`.
- `LadderCertificate`: the parity bit `p` with `χ_D(−N) = (−1)^p`, the amplitude bit `a`, the rung certificate
  `RungCert p a`, and `rank E(ℚ) = p + 2a`. The rung certificates are:
  - `(0, 0)`: `L(F, 1) ≠ 0`;
  - `(1, 0)`: `L′(F, 1) ≠ 0`;
  - `(0, 1)`: `L(F, 1) = 0` and `Σ aₘ K₂ > 0`;
  - `(1, 1)`: `L′(F, 1) = 0` and `Σ aₘ K₃ > 0`.
- `LadderCertificate.ord_eq_parity_add_two_mul`, `ord_eq_parityBit_add_two_mul`:
  `ord_{s=1} L(E, s) = p + 2a = π_D + 2a`.
- `weakBSD_of_ladderCertificate`: weak BSD, rung by rung through the corpus's rules:
  - rung 0: `Corners.Twists.weakBSD_of_analyticRankZeroTwist`;
  - rung 1: `weakBSD_of_rankOneTwist`;
  - rung 2: `RankTwoTwist.Rule.weakBSD_of_grossTwistCertificate`;
  - rung 3: `RankThree.weakBSD_of_rankThreeCertificate`.
- `LadderCertificate.ofGrossTwistCertificate`, `ofRankThreeCertificate`, `ofHeegnerTwistCertificate`,
  `ofAmplitude`: constructors.
- `weakBSD_of_amplitude`: **the rule for curves**. An amplitude datum with its classical input, the series
  certificate when the amplitude vanishes, and `rank E(ℚ) = π_D + 2·[t_D = 0]` give weak BSD.
- `weakBSD_of_grossTwistCertificate_of_grossDatum`, `weakBSD_of_heegnerTwistCertificate_of_rule`: the corpus's
  rung-2 and rung-3 certificates through `weakBSD_of_amplitude`.
- `RungCertificate`, `weakBSD_of_rungCertificate`: rung `p + 2j` for every `j`.
- `weakBSD_of_rungFour`, `weakBSD_of_rungFive`, `weakBSD_of_rungFour_of_grossDatum`,
  `weakBSD_of_rungFive_of_heegnerDatum`: rungs 4 and 5. The amplitude gives the first vanishing
  (`L(F, 1) = 0`, resp. `L′(F, 1) = 0`); the second (`L″(F, 1) = 0`, resp. `L‴(F, 1) = 0`) is a hypothesis.

### Instances

| Rung | Curve | Module | Route | Hypotheses |
|---|---|---|---|---|
| 0 | `E₉₉ = 11a3 ⊗ χ₋₃` | `Rung0` | inert datum `t = 2ψ₁ = −2` (corner formula); `ord_twist99`, `weakBSD_E99_of_rule` | none |
| 1 | `M17 = 17a1 ⊗ χ₋₈` | `Rung1` | ladder certificate `(1, 0)`, `L′ ≠ 0` from `TwistFamily.Deriv17`; `ord_twist17`, `weakBSD_M17_of_rule` | none |
| 2 | the eight twists of 1.322 | `Rung2` | inert datum `t = 0` (`gross_formula_N_mD`); `ord_N_mD`, `weakBSD_N_mD_of_rule` | none |
| 3 | `37b1 ⊗ χ₋₁₃₉` | `Rung3` | split datum (`heegnerQ`, `β = 3`); `ord_139`, `weakBSD_139_of_rule`, `weakBSD_139_of_ladder` | `htors`, `GrossZagier bridge37b`, `rank ≤ 3` |

The eight rung-2 pairs are `(19, −23)`, `(11, −47)`, `(11, −103)`, `(19, −83)`, `(109, −59)`, `(67, −83)`,
`(109, −67)` and `(67, −131)`.

## 3. Named hypotheses

- **`GrossPrime.GrossProp64 N L hD c`** (corpus). This is Gross's Proposition 6.4 for the Gross point `c_D`
  (B. Gross, *Heights and the special values of L-series*, CMS Conf. Proc. 7 (1987), Prop. 6.4). It enters only
  through `GrossInertDatum.ofGrossFormula`. The instances use the per-pair proofs in `GrossPrime/Q*GrossPrimeD.lean`
  and `Corners/Twists/Inert11.lean`, so they carry no hypothesis.
- **`RankThree.GrossZagier B`** (corpus, unchanged). If the Heegner trace has finite order, then
  `d/ds [L(f, s) L(f ⊗ χ_D, s)] = 0` at `s = 1`. Sources: B. Gross and D. Zagier, *Heegner points and derivatives
  of L-series*, Invent. Math. 84 (1986), Theorem V.2.1; S.-W. Zhang, Ann. of Math. 153 (2001); X. Yuan, S.-W. Zhang
  and W. Zhang, Ann. of Math. Stud. 184 (2013).
- **`RankLadder.GrossZagierNonTorsion B`** (new). If the Heegner trace has infinite order, then
  `d/ds [L(f, s) L(f ⊗ χ_D, s)] ≠ 0` at `s = 1`. It uses the conventions of `RankThree.GrossZagier`.
  - Sources: the same formula, `L′(W/K, 1) = c_{W,K} ĥ(y_K)` with `c_{W,K} ≠ 0` (Gross–Zagier 1986,
    Theorem V.2.1 and Corollary V.2.2).
  - The Néron–Tate height is positive definite on `W(K) ⊗ ℝ`. Tau Ceti has
    `Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder` for this step.
  - The rule uses it only on the split rung with `t_D ≠ 0`. No instance in this lane uses it: rung 1 is certified
    through the `L′` series.

`Amplitude.ClassicalInput` asks for each direction only in its own case: `GrossZagier` when `y_D` is torsion, and
`GrossZagierNonTorsion` when it is not.

## 4. Classical inputs per rung

| Rung | Analytic input | Status in the corpus |
|---|---|---|
| 0 | Gross's formula, `t_D ≠ 0` | proved per `D` (`GrossProp64` per pair); T022 (Eichler's optimal embeddings) would give every `D` |
| 1 | Gross–Zagier, non-torsion direction; or the `L′` series certificate | named hypothesis; the series certificate is proved for `M17` |
| 2 | Gross's formula, `t_D = 0`; the `K₂` series certificate | proved per pair; T022 would give every `D` |
| 3 | Gross–Zagier, torsion direction; the `K₃` series certificate | named hypothesis (T001 holomorphic projection, T002 Rankin–Selberg derivative, T020 Néron local heights); series proved for `−139` |
| 4 | Gross amplitude `t_D = 0` gives `L(F, 1) = 0`; `L″(F, 1) = 0` is a hypothesis; the `K₄` certificate | no classical formula gives `L″(F, 1) = 0` |
| 5 | Heegner torsion and Gross–Zagier give `L′(F, 1) = 0`; `L‴(F, 1) = 0` is a hypothesis; the `K₅` certificate | no classical formula gives `L‴(F, 1) = 0` |

**Search record (17 Dec 2026).**

- `octo` over Mathlib, with the queries "Gross–Zagier formula derivative of L-function Heegner point height",
  "Heegner point on modular curve", "Neron–Tate canonical height positive definite", "Gross formula central value
  quaternion algebra" and "optimal embedding quadratic order quaternion order Eichler". The nearest hits were
  heights and `Eₖ` derivatives, at distances 0.85 to 0.92. None states the Gross–Zagier formula, Gross's formula, a
  Heegner point or an optimal embedding.
- A grep of the Tau Ceti tree (`gross.?zagier`, `heegner`, `waldspurger`, `optimal embedding`). The matches are
  citations, the class-number-one Heegner discriminants, and Burungale–Tian in a reference list. There is no
  Gross–Zagier statement. `canonicalHeight_eq_zero_iff_isOfFinAddOrder` is present.
- In the corpus, `RankThree.GrossZagier` is the only Gross–Zagier statement, and `GrossPrime.GrossProp64` is the
  only open input of Gross's formula. The task files `T001`, `T002`, `T020` and `T022` are open.

## 5. Open items

- The non-torsion direction of Gross–Zagier (`GrossZagierNonTorsion`) and its torsion direction
  (`RankThree.GrossZagier`) are hypotheses. With T001, T002 and T020 they would follow from the corpus.
- `GrossProp64` for every `D` (T022). This would make rungs 0 and 2 hold for every inert `D` at once, instead of
  pair by pair.
- At `37b1 ⊗ χ₋₁₃₉`, three items of 1.325 remain hypotheses: the finite order of the Heegner trace, `rank E(ℚ) ≤ 3`
  and `GrossZagier bridge37b`.
- Rungs 4 and 5. The machinery is in place, from the `K_k` series for every `k` to the rung-`j` rule. The second
  vanishing `L^{(π+2)}(F, 1) = 0` is a hypothesis, and no curve in the corpus is offered at these rungs.
- The parity `π_D` is supplied by `χ_D(−N)`. Deriving `π_D = 1` from the Heegner residue `β² ≡ D (mod 4N)` is not
  stated.

## 6. Verification

- Each module was built under the memory cap, one at a time: `Parity`, `Deriv`, `Analytic`, `Rule`, `Rung0`, `Rung1`,
  `Rung2`, `Rung3`. A clean rebuild of the eight modules (17 Dec 2026) peaked at 5.71 GB resident (`Rule`), with no
  warnings. Each module elaborates in under 4 s.
- `#print axioms` was checked for 51 headline theorems, including every theorem named in §2 and the instances. Each
  shows only `propext`, `Classical.choice` and `Quot.sound`.
- The files use no `sorry`, `axiom` or `native_decide`.

Classical links: E. Hecke (the functional equation); B. Birch, *Elliptic curves and modular functions*, Symp. Math. 4
(1970) (the twisting lemma); J.-L. Waldspurger (1981) and B. Gross (1987) (the inert amplitude); B. Gross and
D. Zagier (1986) (the split amplitude); J. Buhler, B. Gross and D. Zagier, Math. Comp. 44 (1985), and J. Cremona,
*Algorithms for modular elliptic curves*, §2.13 (the derivative series).
