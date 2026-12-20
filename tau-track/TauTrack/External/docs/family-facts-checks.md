# Local reduction and ordinary primes in the four twist families

These five modules supply local facts for [Statement.lean](../Statement.lean).
All requested local assertions were proved. The order bounds in `PrimaryParts`
remain separate hypotheses. In particular the progression below supplies
inertness and ordinarity, leaving N ∤ A/2 as a separate condition.

## Verification

The base was `61ecd5c7`. Each module compiled separately with Lean
`v4.37.0-rc1` under `MemoryMax=8G`, `MemorySwapMax=0`, `-M 7200` and `-j2`.
The builds used cached dependencies from `b0da4114` with unchanged imported
sources. Tau Ceti's `MinimalModel.OrdinaryReduction` was compiled separately
from the pinned revision. These were targeted module builds. A full repository
build was not run.

The final checks imported [Statement.lean](../Statement.lean),
[Reduction.lean](../Reduction.lean) and [Progression.lean](../Progression.lean)
together under the same cap. A separate in-memory check also elaborated the
`6e3353ed` version of Statement with the two new imports.

Below are Lean's `#check` and `#print axioms` outputs for all 39 public theorems,
grouped by module. In the printed types the numerals in each `¬IsSquare`
predicate belong to `ZMod q`. The signatures in the source give these types
explicitly. Each theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`.

## [Vocabulary.lean](../Vocabulary.lean)

For any rational Weierstrass curve, `GoodAt`, `MultiplicativeAt`,
`SplitMultiplicativeAt` and `AdditiveAt` apply the corresponding Mathlib
predicates to the minimal equation over ℤ localized at (p). The trace `ap`
counts points of the reduced cubic, including singular points. For elliptic
curves `minimalDiscVal` uses Tau Ceti's `localMinimalDiscriminantValuation`.
Changes of variables over ℚ preserve all six predicates, the trace and the
valuation.

The two trace tests at good primes agree with Tau Ceti's geometric predicates
by `hasGoodOrdinaryReduction_iff_not_dvd_frobeniusTrace` and
`hasGoodSupersingularReduction_iff_dvd_frobeniusTrace`. The comparison with
integral equations uses `exists_smul_minimal_eq_minimal`,
`exists_smul_reduction_eq_of_isMinimal_smul`,
`HasSplitMultiplicativeReduction.of_isMinimal_smul`,
`frobeniusTrace_map_ringEquiv` and
`valuation_Δ_eq_exp_neg_localMinimalDiscriminantValuation`.
The Hasse estimate `frobeniusTrace_sq_le_four_mul_card` rules out nonzero
multiples of p for p ≥ 5.

<details>
<summary>Lean signatures and axiom dependencies for 20 public theorems</summary>

```text
TauTrack.External.ordinaryAt_iff_hasGoodOrdinaryReduction (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
  TauTrack.External.OrdinaryAt E p ↔
    WeierstrassCurve.HasGoodOrdinaryReduction (TauTrack.External.localRing p) p
      (WeierstrassCurve.minimal (TauTrack.External.localRing p) E)
TauTrack.External.supersingularAt_iff_hasGoodSupersingularReduction (E : WeierstrassCurve ℚ) (p : ℕ)
  [Fact (Nat.Prime p)] :
  TauTrack.External.SupersingularAt E p ↔
    WeierstrassCurve.HasGoodSupersingularReduction (TauTrack.External.localRing p) p
      (WeierstrassCurve.minimal (TauTrack.External.localRing p) E)
TauTrack.External.reduction_trichotomy (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
  TauTrack.External.GoodAt E p ∨ TauTrack.External.MultiplicativeAt E p ∨ TauTrack.External.AdditiveAt E p
TauTrack.External.goodAt_iff_ordinary_or_supersingular (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
  TauTrack.External.GoodAt E p ↔ TauTrack.External.OrdinaryAt E p ∨ TauTrack.External.SupersingularAt E p
TauTrack.External.multiplicativeAt_iff (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] :
  TauTrack.External.MultiplicativeAt E p ↔ ¬TauTrack.External.GoodAt E p ∧ ¬TauTrack.External.AdditiveAt E p
TauTrack.External.ap_of_split (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)]
  (h : TauTrack.External.SplitMultiplicativeAt E p) : TauTrack.External.ap E p = 1
TauTrack.External.ap_of_additive (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)]
  (h : TauTrack.External.AdditiveAt E p) : TauTrack.External.ap E p = 0
TauTrack.External.minimalDiscVal_eq_zero_iff (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] [E.IsElliptic] :
  TauTrack.External.minimalDiscVal E p = 0 ↔ TauTrack.External.GoodAt E p
TauTrack.External.goodAt_smul (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)]
  (C : WeierstrassCurve.VariableChange ℚ) : TauTrack.External.GoodAt (C • E) p ↔ TauTrack.External.GoodAt E p
TauTrack.External.additiveAt_smul (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] [E.IsElliptic]
  (C : WeierstrassCurve.VariableChange ℚ) : TauTrack.External.AdditiveAt (C • E) p ↔ TauTrack.External.AdditiveAt E p
TauTrack.External.multiplicativeAt_smul (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] [E.IsElliptic]
  (C : WeierstrassCurve.VariableChange ℚ) :
  TauTrack.External.MultiplicativeAt (C • E) p ↔ TauTrack.External.MultiplicativeAt E p
TauTrack.External.splitMultiplicativeAt_smul (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] [E.IsElliptic]
  (C : WeierstrassCurve.VariableChange ℚ) :
  TauTrack.External.SplitMultiplicativeAt (C • E) p ↔ TauTrack.External.SplitMultiplicativeAt E p
TauTrack.External.minimalDiscVal_smul (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] [E.IsElliptic]
  (C : WeierstrassCurve.VariableChange ℚ) :
  TauTrack.External.minimalDiscVal (C • E) p = TauTrack.External.minimalDiscVal E p
TauTrack.External.ap_smul (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] [E.IsElliptic]
  (C : WeierstrassCurve.VariableChange ℚ) : TauTrack.External.ap (C • E) p = TauTrack.External.ap E p
TauTrack.External.ordinaryAt_smul (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] [E.IsElliptic]
  (C : WeierstrassCurve.VariableChange ℚ) : TauTrack.External.OrdinaryAt (C • E) p ↔ TauTrack.External.OrdinaryAt E p
TauTrack.External.supersingularAt_smul (E : WeierstrassCurve ℚ) (p : ℕ) [Fact (Nat.Prime p)] [E.IsElliptic]
  (C : WeierstrassCurve.VariableChange ℚ) :
  TauTrack.External.SupersingularAt (C • E) p ↔ TauTrack.External.SupersingularAt E p
TauTrack.External.ap_of_minimal {E : WeierstrassCurve ℚ} {p : ℕ} [Fact (Nat.Prime p)] [E.IsElliptic]
  {V : WeierstrassCurve ℤ} (hV : V.baseChange ℚ = E)
  (hm : WeierstrassCurve.IsMinimal (TauTrack.External.localRing p) E) :
  TauTrack.External.ap E p = (V.map (Int.castRingHom (ZMod p))).frobeniusTrace
TauTrack.External.minimalDiscVal_of_factor {E : WeierstrassCurve ℚ} {p : ℕ} [Fact (Nat.Prime p)] [E.IsElliptic]
  {V : WeierstrassCurve ℤ} (hV : V.baseChange ℚ = E) (hm : WeierstrassCurve.IsMinimal (TauTrack.External.localRing p) E)
  {e : ℕ} {d : ℤ} (hΔ : V.Δ = ↑p ^ e * d) (hd : ¬↑p ∣ d) : TauTrack.External.minimalDiscVal E p = e
TauTrack.External.goodAt_of_model {E : WeierstrassCurve ℚ} {p : ℕ} [Fact (Nat.Prime p)] [E.IsElliptic]
  {V : WeierstrassCurve ℤ} (hV : V.baseChange ℚ = E) (hm : WeierstrassCurve.IsMinimal (TauTrack.External.localRing p) E)
  (hd : ¬↑p ∣ V.Δ) : TauTrack.External.GoodAt E p
TauTrack.External.ordinaryAt_of_ap_ne_zero {E : WeierstrassCurve ℚ} {p : ℕ} [Fact (Nat.Prime p)]
  (hg : TauTrack.External.GoodAt E p) (hp : 5 ≤ p) (hn : TauTrack.External.ap E p ≠ 0) :
  TauTrack.External.OrdinaryAt E p
```

```text
'TauTrack.External.ordinaryAt_iff_hasGoodOrdinaryReduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.supersingularAt_iff_hasGoodSupersingularReduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TauTrack.External.reduction_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.goodAt_iff_ordinary_or_supersingular' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.multiplicativeAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.ap_of_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.ap_of_additive' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.minimalDiscVal_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.goodAt_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.additiveAt_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.multiplicativeAt_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.splitMultiplicativeAt_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.minimalDiscVal_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.ap_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.ordinaryAt_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.supersingularAt_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.ap_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.minimalDiscVal_of_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.goodAt_of_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.ordinaryAt_of_ap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## [BaseCurves.lean](../BaseCurves.lean)

The four instances of `BaseFacts` give global minimality, `IsSemistable ℤ E`,
good reduction exactly away from N, multiplicative reduction with trace 1 at
N, and the following values.

| E | N | v_N(Δ_min) | a₃ |
|---|---:|---:|---:|
| 17a1 | 17 | 4 | 0 |
| 73a1 | 73 | 2 | 0 |
| 89b1 | 89 | 2 | 2 |
| 113a1 | 113 | 2 | 2 |

The field `super_zero` gives aₚ(E) = 0 at every odd supersingular prime.
The check at 3 matters because the Hasse interval there also allows ±3.

The proofs reuse `isGlobalMinimal_baseChange_of_isCoprime`,
`isSemistable_baseChange_of_isCoprime`,
`isSemistable_iff_forall_hasGoodReduction_or_hasMultiplicativeReduction`,
`isCoprime_c₄_Δ_curve17a1`, `isCoprime_c₄_Δ_nsCurve1` and the four existing
discriminant and level trace computations. At 3, the last two curves use
`frobeniusTrace_curve89_p3` and `frobeniusTrace_curve113_p3`. The first two
use `frobeniusTrace_curve17a1` and `frobeniusTrace_curve73a1` followed by
kernel checks on the nine affine coordinate pairs.

<details>
<summary>Lean signatures and axiom dependencies for 5 public theorems</summary>

```text
TauTrack.External.BaseFacts.good_iff {E : WeierstrassCurve ℚ} [E.IsElliptic] {N e : ℕ} [Fact (Nat.Prime N)] {a : ℤ}
  (B : TauTrack.External.BaseFacts E N e a) {p : ℕ} [Fact (Nat.Prime p)] : TauTrack.External.GoodAt E p ↔ p ≠ N
TauTrack.External.base17 : TauTrack.External.BaseFacts TauTrack.BSDLadder.Level17.E17Q 17 4 0
TauTrack.External.base73 : TauTrack.External.BaseFacts TauTrack.Level73.E73Q 73 2 0
TauTrack.External.base89 : TauTrack.External.BaseFacts TauTrack.Level89.E89Q 89 2 2
TauTrack.External.base113 : TauTrack.External.BaseFacts TauTrack.Level113.E113Q 113 2 2
```

```text
'TauTrack.External.BaseFacts.good_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.base17' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.base73' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.base89' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.base113' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## [Reduction.lean](../Reduction.lean)

For every family prime q and all integers t, n with t² − 4n = −q,
`TwistFacts` shows that the given twist W is globally minimal. Good reduction
occurs exactly away from N and q, including at 2. At q the reduction is
additive and v_q(Δ_min) = 6, including when q = 3. At N the valuation stays
equal to that of E. The trace changes from 1 to −1 by inertness. Positive
valuation excludes good reduction, and the trace excludes additive and
split multiplicative reduction. This proves nonsplit multiplicative reduction.

The field `trace` gives aₚ(W) = χ₋q(p) aₚ(E) at **every** prime. Since the
character squares to 1 away from q, ordinarity and supersingularity agree
for W and E at every p ≠ q.

The proof uses `isGlobalMinimal_quadraticTwistOf`,
`not_pow_six_dvd_of_eq_pow`, `not_sq_dvd_of_isFundamentalDiscr`,
`Δ_quadraticTwistOf`, `c₄_quadraticTwistOf`,
`IsGlobalMinimal.hasAdditiveReduction_minimal_iff`,
`frobeniusTrace_twist_odd`, `frobeniusTrace_two_twist`, the two existing
characteristic-two computations for each curve, `chi_inert` and `chiZ_sq`.

<details>
<summary>Lean signatures and axiom dependencies for 8 public theorems</summary>

```text
TauTrack.External.TwistFacts.good_iff {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {N q e : ℕ}
  [hN : Fact (Nat.Prime N)] [hq : Fact (Nat.Prime q)] {h4 : q % 4 = 3} (H : TauTrack.External.TwistFacts E W N q e h4)
  {p : ℕ} [hp : Fact (Nat.Prime p)] : TauTrack.External.GoodAt W p ↔ p ≠ N ∧ p ≠ q
TauTrack.External.TwistFacts.additive_iff {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {N q e : ℕ}
  [hN : Fact (Nat.Prime N)] [hq : Fact (Nat.Prime q)] {h4 : q % 4 = 3} (H : TauTrack.External.TwistFacts E W N q e h4)
  {p : ℕ} [hp : Fact (Nat.Prime p)] : TauTrack.External.AdditiveAt W p ↔ p = q
TauTrack.External.TwistFacts.ordinary_iff {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {N q e : ℕ}
  [hN : Fact (Nat.Prime N)] [hq : Fact (Nat.Prime q)] {h4 : q % 4 = 3} (H : TauTrack.External.TwistFacts E W N q e h4)
  {p : ℕ} [hp : Fact (Nat.Prime p)] (hpq : p ≠ q) : TauTrack.External.OrdinaryAt W p ↔ TauTrack.External.OrdinaryAt E p
TauTrack.External.TwistFacts.supersingular_iff {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {N q e : ℕ}
  [hN : Fact (Nat.Prime N)] [hq : Fact (Nat.Prime q)] {h4 : q % 4 = 3} (H : TauTrack.External.TwistFacts E W N q e h4)
  {p : ℕ} [hp : Fact (Nat.Prime p)] (hpq : p ≠ q) :
  TauTrack.External.SupersingularAt W p ↔ TauTrack.External.SupersingularAt E p
TauTrack.External.reduction17 {q : ℕ} [hq : Fact (Nat.Prime q)] {t n : ℤ} (h4 : q % 4 = 3) (hi : ¬IsSquare 17)
  (ht : t ^ 2 - 4 * n = -↑q) :
  TauTrack.External.TwistFacts TauTrack.BSDLadder.Level17.E17Q (TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf ↑t ↑n)
    17 q 4 h4
TauTrack.External.reduction73 {q : ℕ} [hq : Fact (Nat.Prime q)] {t n : ℤ} (h4 : q % 4 = 3) (hi : ¬IsSquare 73)
  (ht : t ^ 2 - 4 * n = -↑q) :
  TauTrack.External.TwistFacts TauTrack.Level73.E73Q (TauTrack.Level73.E73Q.quadraticTwistOf ↑t ↑n) 73 q 2 h4
TauTrack.External.reduction89 {q : ℕ} [hq : Fact (Nat.Prime q)] {t n : ℤ} (h4 : q % 4 = 3) (hi : ¬IsSquare 89)
  (ht : t ^ 2 - 4 * n = -↑q) :
  TauTrack.External.TwistFacts TauTrack.Level89.E89Q (TauTrack.Level89.E89Q.quadraticTwistOf ↑t ↑n) 89 q 2 h4
TauTrack.External.reduction113 {q : ℕ} [hq : Fact (Nat.Prime q)] {t n : ℤ} (h4 : q % 4 = 3) (hi : ¬IsSquare 113)
  (ht : t ^ 2 - 4 * n = -↑q) :
  TauTrack.External.TwistFacts TauTrack.Level113.E113Q (TauTrack.Level113.E113Q.quadraticTwistOf ↑t ↑n) 113 q 2 h4
```

```text
'TauTrack.External.TwistFacts.good_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.TwistFacts.additive_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.TwistFacts.ordinary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.TwistFacts.supersingular_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.reduction17' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.reduction73' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.reduction89' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.reduction113' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## [Ordinary.lean](../Ordinary.lean)

At levels 73, 89 and 113, `frobeniusTrace_mod_four73`,
`frobeniusTrace_mod_four89` and `frobeniusTrace_mod_four113` give a_q ≡ 2
modulo 4 for family primes q ≥ 5. At level 17, `frob_eight17` gives
a_q ≡ 4 modulo 8 when q ≡ 7 modulo 8. In both cases
`ap_of_minimal` and `ordinaryAt_of_ap_ne_zero` turn the nonzero trace
into `OrdinaryAt E q`.

<details>
<summary>Lean signatures and axiom dependencies for 4 public theorems</summary>

```text
TauTrack.External.ordinary17 {q : ℕ} [Fact (Nat.Prime q)] (h8 : q % 8 = 7) (hi : ¬IsSquare 17) :
  TauTrack.External.OrdinaryAt TauTrack.BSDLadder.Level17.E17Q q
TauTrack.External.ordinary73 {q : ℕ} [Fact (Nat.Prime q)] (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬IsSquare 73) :
  TauTrack.External.OrdinaryAt TauTrack.Level73.E73Q q
TauTrack.External.ordinary89 {q : ℕ} [Fact (Nat.Prime q)] (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬IsSquare 89) :
  TauTrack.External.OrdinaryAt TauTrack.Level89.E89Q q
TauTrack.External.ordinary113 {q : ℕ} [Fact (Nat.Prime q)] (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬IsSquare 113) :
  TauTrack.External.OrdinaryAt TauTrack.Level113.E113Q q
```

```text
'TauTrack.External.ordinary17' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.ordinary73' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.ordinary89' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.ordinary113' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## [Progression.lean](../Progression.lean)

Every prime q ≡ 431 modulo 99,845,896 satisfies q ≡ 7 modulo 8, the four
nonsquare conditions and all four `OrdinaryAt` conclusions. Such primes
exist above every natural bound. The only kernel enumerations here are the
nonsquare checks for 431 modulo 17, 73, 89 and 113. The transfer to
`ZMod q` uses `legendreSym.quadratic_reciprocity_one_mod_four` and
`legendreSym.eq_neg_one_iff'`. Unboundedness uses
`Nat.forall_exists_prime_gt_and_modEq`.

<details>
<summary>Lean signatures and axiom dependencies for 2 public theorems</summary>

```text
TauTrack.External.ordinary_of_progression {q : ℕ} [Fact (Nat.Prime q)] (hr : q ≡ 431 [MOD 99845896]) :
  q % 8 = 7 ∧
    ¬IsSquare 17 ∧
      ¬IsSquare 73 ∧
        ¬IsSquare 89 ∧
          ¬IsSquare 113 ∧
            TauTrack.External.OrdinaryAt TauTrack.BSDLadder.Level17.E17Q q ∧
              TauTrack.External.OrdinaryAt TauTrack.Level73.E73Q q ∧
                TauTrack.External.OrdinaryAt TauTrack.Level89.E89Q q ∧
                  TauTrack.External.OrdinaryAt TauTrack.Level113.E113Q q
TauTrack.External.progression (X : ℕ) :
  ∃ q > X,
    ∃ (x : Fact (Nat.Prime q)),
      q ≡ 431 [MOD 99845896] ∧
        q % 8 = 7 ∧
          ¬IsSquare 17 ∧
            ¬IsSquare 73 ∧
              ¬IsSquare 89 ∧
                ¬IsSquare 113 ∧
                  TauTrack.External.OrdinaryAt TauTrack.BSDLadder.Level17.E17Q q ∧
                    TauTrack.External.OrdinaryAt TauTrack.Level73.E73Q q ∧
                      TauTrack.External.OrdinaryAt TauTrack.Level89.E89Q q ∧
                        TauTrack.External.OrdinaryAt TauTrack.Level113.E113Q q
```

```text
'TauTrack.External.ordinary_of_progression' depends on axioms: [propext, Classical.choice, Quot.sound]
'TauTrack.External.progression' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
