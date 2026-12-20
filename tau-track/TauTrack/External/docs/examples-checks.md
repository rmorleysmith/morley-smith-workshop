# Explicit orders of Ш under the cited hypotheses

Import `TauTrack.External.Examples`. Each row gives the order **and**
`FormalConjectures.StrongBSD W.toAffine` for the concrete model
`W := E.quadraticTwistOf 1 n`, where $1-4n=-q$. The numerical amplitudes and
local checks are unconditional. The order and BSD conclusions depend on the
indicated propositions in [Sources.lean](../Sources.lean).

| E | q | n | A | B | #Ш | Sufficient inputs | Theorem in `TauTrack.External` |
|---|---:|---:|---:|---:|---:|---|---|
| 17a1 | 7 | 2 | -2 | -1 | **1** | K, Ad | `example17_7` |
| 17a1 | 139 | 35 | -6 | -3 | **9** | K, Ad, S at 3 | `example17_139_inputs` |
| 17a1 | 227 | 57 | -10 | -5 | **25** | K, Ad, O at 5 | `example17_227_inputs` |
| 17a1 | 431 | 108 | -2 | -1 | **1** | K, Ad | `example17_431` |
| 73a1 | 431 | 108 | -6 | -3 | **9** | K, Ad, S at 3 | `example73_431_inputs` |
| 89b1 | 431 | 108 | 2 | 1 | **1** | K, Ad | `example89_431` |
| 113a1 | 431 | 108 | 6 | 3 | **9** | K, Ad, O at 3 | `example113_431_inputs` |
| 73a1 | 631 | 158 | 10 | 5 | **25** | K, Ad, O at 5 | `example73_631_inputs` |
| 89b1 | 23 | 6 | -6 | -3 | **9** | K, Ad, O at 3 | `example89_23_inputs` |
| 113a1 | 59 | 15 | -6 | -3 | **9** | K, Ad, O at 3 | `example113_59_inputs` |

Here K denotes `KatoBound`, Ad denotes `AdditiveTwistFormula`, O denotes
`OrdinaryFormula` and S denotes `SupersingularFormula`. The prime next to O or S is
the sole prime dividing |B|. Ad is used at q even when q does not divide B.

* For |B| = 1 the named result takes K and Ad. At q = 431 the suffix
  `_of_cited` gives the version with the full bundle.
* For |B| > 1, drop `_inputs` for the statement assuming `Cited`. For example,
  `example73_631_inputs` needs K, Ad and O. Each chosen extra member at levels
  73, 89 and 113 has the smallest qualifying q with |B| > 1 and all primes
  dividing B ordinary for its level in [the table](criterion_table.tsv).
* `examples431` proves all four conclusions together from `Cited`.

## Scope and checks

All ten targets and all four general unit theorems compiled. No target exceeded
the cap and no existing file needed a change. The [README](../README.md) still
describes the earlier state without named orders. Its file list and final
“What is not done” bullet can now point here. The cited propositions remain
explicit hypotheses. The lower bound when N divides B is discussed separately
in the [level-prime note](level-prime-note.md).

Each row below is a separate Lean `v4.37.0-rc1` process in a systemd user scope
with `MemoryMax=8G`, `MemorySwapMax=0`, `-M 7200`, `-j2`, and the workshop
elaboration options. We ran Lean directly, reusing compiled dependencies from
a checkout with identical Lean sources and package pins. Each new module was
compiled to its own olean in the new worktree, one module per call. The final
audit imported `TauTrack.External.Examples` through standard input. No full
workshop rebuild was run. Times and maximum resident set sizes are GNU time
`%e` and `%M` for the Lean process, including imports. They vary with caching.

| Final build or check | Seconds | Peak RSS (KiB) |
|---|---:|---:|
| [UnitCases.lean](../UnitCases.lean) | 2.65 | 5282196 |
| [PrimeCases.lean](../PrimeCases.lean) | 3.27 | 5298492 |
| [ExampleAmplitudes.lean](../ExampleAmplitudes.lean) | 6.02 | 5252536 |
| [ExampleTraces.lean](../ExampleTraces.lean) | 2.43 | 5143560 |
| [Examples.lean](../Examples.lean) | 4.09 | 5409248 |
| Combined import and theorem audit | 1.82 | 5320936 |

### Individual evaluations

We also checked each amplitude in isolation via standard input under the same
limits. “Existing amplitude” measures applying an imported proof. “Existing
vector” measures taking its signed dot product. “New counts” includes the
full coordinate proofs and dot product. All vectors follow the order in the
level's `S` matrix list.

| N | q | Embedding vector | Evaluation | Seconds | Peak RSS (KiB) |
|---:|---:|---|---|---:|---:|
| 17 | 7 | 0, 2 | existing vector | 1.70 | 5160820 |
| 17 | 139 | 0, 6 | existing amplitude | 1.96 | 5307624 |
| 17 | 227 | 0, 10 | existing amplitude | 1.69 | 5307768 |
| 17 | 431 | 30, 32 | new counts | 1.94 | 5223992 |
| 73 | 431 | 6, 8, 8, 8, 6, 6 | new counts | 2.15 | 5197280 |
| 89 | 431 | 12, 8, 6, 6, 4, 2, 4, 8 | new counts | 2.34 | 5200672 |
| 113 | 431 | 6, 4, 4, 4, 4, 6, 6, 4, 4, 4 | new counts | 2.31 | 5205424 |
| 73 | 631 | 6, 4, 2, 2, 6, 6 | new counts | 2.20 | 5206352 |
| 89 | 23 | 0, 0, 2, 2, 2, 0, 0, 0 | existing vector | 1.83 | 5167284 |
| 113 | 59 | 0, 2, 0, 0, 0, 0, 0, 0, 2, 2 | existing vector | 2.16 | 5170012 |

Each isolated trace check includes its ordinary reduction proof.

| N | Prime | Trace | Seconds | Peak RSS (KiB) |
|---:|---:|---:|---:|---:|
| 17 | 139 | -8 | 1.84 | 5128136 |
| 17 | 227 | -24 | 1.80 | 5130304 |
| 17 | 5 | -2 | 1.75 | 5125616 |
| 73 | 5 | 2 | 1.85 | 5123368 |

## Theorem audit by module

For each of the 41 public theorems the blocks give the output of `#check`
followed by `#print axioms`. Each dependency list contains only `propext`,
`Classical.choice` and `Quot.sound`. In the printed types `¬IsSquare N`
uses `ZMod q`, `↑` denotes a cast, and `⋯` elides an ellipticity proof.
The hypotheses in a theorem's type are separate from its axiom dependencies.

### [UnitCases.lean](../UnitCases.lean)

For q ≥ 5 in any family with |A/2| = 1, K and Ad give #Ш = 1 and strong
BSD. Level 17 takes `OrdinaryAt E17Q q` explicitly. The other levels use
`ordinary73`, `ordinary89` and `ordinary113`. These proofs pair the respective
`nonvanishing`, `base` and `reduction` theorems with
[`parts_of_unit`](../Criterion.lean) and [`order_of_parts`](../Statement.lean).
The fourth clause applies because a prime cannot divide 1.

```text
TauTrack.External.unit17 {q : ℕ} [Fact (Nat.Prime q)] {t n : ℤ} (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬IsSquare 17)
  (ht : t ^ 2 - 4 * n = -↑q) (ho : TauTrack.External.OrdinaryAt TauTrack.BSDLadder.Level17.E17Q q)
  (h : (TauTrack.Corners.ShaAmplitude.Level17.amp17 (-↑q) / 2).natAbs = 1) :
  let W := TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf ↑t ↑n;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      Nat.card ↥W.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.unit17' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.unit73 {q : ℕ} [Fact (Nat.Prime q)] {t n : ℤ} (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬IsSquare 73)
  (ht : t ^ 2 - 4 * n = -↑q) (h : (TauTrack.Corners.ShaAmplitude.Level73.amp73 (-↑q) / 2).natAbs = 1) :
  let W := TauTrack.Level73.E73Q.quadraticTwistOf ↑t ↑n;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      Nat.card ↥W.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.unit73' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.unit89 {q : ℕ} [Fact (Nat.Prime q)] {t n : ℤ} (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬IsSquare 89)
  (ht : t ^ 2 - 4 * n = -↑q) (h : (TauTrack.Corners.ShaAmplitude.Level89.amp89 (-↑q) / 2).natAbs = 1) :
  let W := TauTrack.Level89.E89Q.quadraticTwistOf ↑t ↑n;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      Nat.card ↥W.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.unit89' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.unit113 {q : ℕ} [Fact (Nat.Prime q)] {t n : ℤ} (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬IsSquare 113)
  (ht : t ^ 2 - 4 * n = -↑q) (h : (TauTrack.Corners.ShaAmplitude.Level113.amp113 (-↑q) / 2).natAbs = 1) :
  let W := TauTrack.Level113.E113Q.quadraticTwistOf ↑t ↑n;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      Nat.card ↥W.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.unit113' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [PrimeCases.lean](../PrimeCases.lean)

For |A/2| = p an odd prime away from N and q, `prime_half` gives #Ш = p² and
strong BSD using K, Ad, and the formula for the indicated reduction type.
The statement requires the base to be ordinary at q ≥ 5 and p to be prime
to the minimal discriminant exponent at N. The proof uses
`centralValue_of_gross`, `half_ne_zero`, `isPrimeDiscriminant_neg_prime`,
`TwistFacts.ordinary_iff`, `TwistFacts.additive_iff` and the image, torsion and
Tamagawa data of `TraceResult`. It constructs `PrimaryParts` and applies
`order_of_parts`. The only nontrivial lower bound is at p. The existing
`parts_core` in [Criterion.lean](../Criterion.lean) is private, so the
specialization proves the inequalities directly.

```text
TauTrack.External.prime_half {N q p e : ℕ} [hN : Fact (Nat.Prime N)] [NeZero N] [hq : Fact (Nat.Prime q)]
  [hp : Fact (Nat.Prime p)] {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A a t n : ℤ} {h4 : q % 4 = 3}
  (H : TauTrack.Corners.InertTwists.TraceResult N q E W A) (F : TauTrack.External.BaseFacts E N e a)
  (T : TauTrack.External.TwistFacts E W N q e h4) (ht : t ^ 2 - 4 * n = -↑q) (hW : W = E.quadraticTwistOf ↑t ↑n)
  (hq5 : 5 ≤ q) (ho : TauTrack.External.OrdinaryAt E q) (hb : (A / 2).natAbs = p) (hp2 : p ≠ 2) (hpN : p ≠ N)
  (hpq : p ≠ q) (he : ¬p ∣ e) (K : TauTrack.External.KatoBound) (Ad : TauTrack.External.AdditiveTwistFormula)
  (source :
    TauTrack.External.OrdinaryAt E p ∧ TauTrack.External.OrdinaryFormula ∨
      TauTrack.External.ap E p = 0 ∧ TauTrack.External.SupersingularFormula) :
  Nat.card ↥W.sha = p ^ 2 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.prime_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [ExampleAmplitudes.lean](../ExampleAmplitudes.lean)

The existing vectors are `emb17_m7`, `emb89_m23` and `emb113_m59` in
[`Q17GrossPrimeD`](../../GrossPrime/Q17GrossPrimeD.lean),
[`Q89GrossPrimeD`](../../GrossPrime/Q89GrossPrimeD.lean) and
[`Q113GrossPrimeD`](../../GrossPrime/Q113GrossPrimeD.lean). For the five new
vectors, [`ncard_ternSet_eq_of_sliceCheck`](../../RankLadder/Rung4/Slices.lean)
combines the cofactor bound `tf_box` with `ncard_ternSet_eq`. Fixing the last
two coordinates leaves a quadratic in the first. The largest individual
`decide +kernel` count covers 15 × 11 lines. The final signed sums have at
most ten entries. No numerical table is an input to the proofs.

```text
TauTrack.External.amplitude17_7 : TauTrack.Corners.ShaAmplitude.Level17.amp17 (-7) = -2
'TauTrack.External.amplitude17_7' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.amplitude17_431 : TauTrack.Corners.ShaAmplitude.Level17.amp17 (-431) = -2
'TauTrack.External.amplitude17_431' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.amplitude73_431 : TauTrack.Corners.ShaAmplitude.Level73.amp73 (-431) = -6
'TauTrack.External.amplitude73_431' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.amplitude89_431 : TauTrack.Corners.ShaAmplitude.Level89.amp89 (-431) = 2
'TauTrack.External.amplitude89_431' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.amplitude113_431 : TauTrack.Corners.ShaAmplitude.Level113.amp113 (-431) = 6
'TauTrack.External.amplitude113_431' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.amplitude73_631 : TauTrack.Corners.ShaAmplitude.Level73.amp73 (-631) = 10
'TauTrack.External.amplitude73_631' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.amplitude89_23 : TauTrack.Corners.ShaAmplitude.Level89.amp89 (-23) = -6
'TauTrack.External.amplitude89_23' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.amplitude113_59 : TauTrack.Corners.ShaAmplitude.Level113.amp113 (-59) = -6
'TauTrack.External.amplitude113_59' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [ExampleTraces.lean](../ExampleTraces.lean)

Apply `ap_of_minimal` with `base17.minimal` or `base73.minimal`, then
[`frobeniusTrace_eq_traceLeg`](../../RankTwoTwist/TraceTable.lean). Each
checked sum counts the y-solutions by Euler's criterion, with at most 227
summands. The nonzero trace and good reduction give ordinarity by
`ordinaryAt_of_ap_ne_zero`. The two counts at 5 certify the ordinary branch
for the twists of levels 17 and 73 with |B| = 5.

```text
TauTrack.External.trace17_139 : TauTrack.External.ap TauTrack.BSDLadder.Level17.E17Q 139 = -8
'TauTrack.External.trace17_139' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.ordinary17_139 : TauTrack.External.OrdinaryAt TauTrack.BSDLadder.Level17.E17Q 139
'TauTrack.External.ordinary17_139' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.trace17_227 : TauTrack.External.ap TauTrack.BSDLadder.Level17.E17Q 227 = -24
'TauTrack.External.trace17_227' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.ordinary17_227 : TauTrack.External.OrdinaryAt TauTrack.BSDLadder.Level17.E17Q 227
'TauTrack.External.ordinary17_227' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.trace17_5 : TauTrack.External.ap TauTrack.BSDLadder.Level17.E17Q 5 = -2
'TauTrack.External.trace17_5' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.ordinary17_5 : TauTrack.External.OrdinaryAt TauTrack.BSDLadder.Level17.E17Q 5
'TauTrack.External.ordinary17_5' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.trace73_5 : TauTrack.External.ap TauTrack.Level73.E73Q 5 = 2
'TauTrack.External.trace73_5' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.ordinary73_5 : TauTrack.External.OrdinaryAt TauTrack.Level73.E73Q 5
'TauTrack.External.ordinary73_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [Examples.lean](../Examples.lean)

The ten closed statements use `twist_elliptic` and the integral presentation
(1, n). Inertness follows from `legendreSym.eq_neg_one_iff`,
`GrossIntegral.inert_m227` or `ordinary_of_progression`. The two amplitudes
already evaluated are [`Capitulation.At139.amplitude`](../../Corners/InertTwists/Class139.lean)
and [`GrossIntegral.amp17_m227`](../../Corners/InertTwists/GrossIntegralExamples.lean).
At q = 139 and 227 we apply `criterion17_of_ordinary` using the two point
counts. The simultaneous result uses `criterion_of_progression` once.
The extra examples use `criterion73`, `criterion89` and `criterion113`.
In each application, evaluating A discharges N ∤ |A/2| in the fourth clause
of `Conclusions`. The proofs with fewer hypotheses use `unit17`, `unit89`
or `prime_half`, with `BaseFacts.three` distinguishing the two cases at 3.

```text
TauTrack.External.example17_7 :
  let W := TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf 1 2;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      Nat.card ↥W.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example17_7' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example17_139_inputs :
  let W := TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf 1 35;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      TauTrack.External.SupersingularFormula →
        Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example17_139_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example17_139 :
  let W := TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf 1 35;
  have hW := ⋯;
  TauTrack.External.Cited → Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example17_139' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example17_227_inputs :
  let W := TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf 1 57;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      TauTrack.External.OrdinaryFormula →
        Nat.card ↥W.sha = 25 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example17_227_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example17_227 :
  let W := TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf 1 57;
  have hW := ⋯;
  TauTrack.External.Cited → Nat.card ↥W.sha = 25 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example17_227' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.examples431 :
  let W17 := TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf 1 108;
  have hW17 := ⋯;
  let W73 := TauTrack.Level73.E73Q.quadraticTwistOf 1 108;
  have hW73 := ⋯;
  let W89 := TauTrack.Level89.E89Q.quadraticTwistOf 1 108;
  have hW89 := ⋯;
  let W113 := TauTrack.Level113.E113Q.quadraticTwistOf 1 108;
  have hW113 := ⋯;
  TauTrack.External.Cited →
    (Nat.card ↥W17.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W17.toAffine) ∧
      (Nat.card ↥W73.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W73.toAffine) ∧
        (Nat.card ↥W89.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W89.toAffine) ∧
          Nat.card ↥W113.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W113.toAffine
'TauTrack.External.examples431' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example17_431 :
  let W := TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf 1 108;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      Nat.card ↥W.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example17_431' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example17_431_of_cited :
  let W := TauTrack.BSDLadder.Level17.E17Q.quadraticTwistOf 1 108;
  have hW := ⋯;
  TauTrack.External.Cited → Nat.card ↥W.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example17_431_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example73_431_inputs :
  let W := TauTrack.Level73.E73Q.quadraticTwistOf 1 108;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      TauTrack.External.SupersingularFormula →
        Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example73_431_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example73_431 :
  let W := TauTrack.Level73.E73Q.quadraticTwistOf 1 108;
  have hW := ⋯;
  TauTrack.External.Cited → Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example73_431' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example89_431 :
  let W := TauTrack.Level89.E89Q.quadraticTwistOf 1 108;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      Nat.card ↥W.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example89_431' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example89_431_of_cited :
  let W := TauTrack.Level89.E89Q.quadraticTwistOf 1 108;
  have hW := ⋯;
  TauTrack.External.Cited → Nat.card ↥W.sha = 1 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example89_431_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example113_431_inputs :
  let W := TauTrack.Level113.E113Q.quadraticTwistOf 1 108;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      TauTrack.External.OrdinaryFormula →
        Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example113_431_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example113_431 :
  let W := TauTrack.Level113.E113Q.quadraticTwistOf 1 108;
  have hW := ⋯;
  TauTrack.External.Cited → Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example113_431' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example73_631_inputs :
  let W := TauTrack.Level73.E73Q.quadraticTwistOf 1 158;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      TauTrack.External.OrdinaryFormula →
        Nat.card ↥W.sha = 25 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example73_631_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example73_631 :
  let W := TauTrack.Level73.E73Q.quadraticTwistOf 1 158;
  have hW := ⋯;
  TauTrack.External.Cited → Nat.card ↥W.sha = 25 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example73_631' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example89_23_inputs :
  let W := TauTrack.Level89.E89Q.quadraticTwistOf 1 6;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      TauTrack.External.OrdinaryFormula →
        Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example89_23_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example89_23 :
  let W := TauTrack.Level89.E89Q.quadraticTwistOf 1 6;
  have hW := ⋯;
  TauTrack.External.Cited → Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example89_23' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example113_59_inputs :
  let W := TauTrack.Level113.E113Q.quadraticTwistOf 1 15;
  have hW := ⋯;
  TauTrack.External.KatoBound →
    TauTrack.External.AdditiveTwistFormula →
      TauTrack.External.OrdinaryFormula →
        Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example113_59_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
TauTrack.External.example113_59 :
  let W := TauTrack.Level113.E113Q.quadraticTwistOf 1 15;
  have hW := ⋯;
  TauTrack.External.Cited → Nat.card ↥W.sha = 9 ∧ TauTrack.BSDBridge.FormalConjectures.StrongBSD W.toAffine
'TauTrack.External.example113_59' depends on axioms: [propext, Classical.choice, Quot.sound]
```
