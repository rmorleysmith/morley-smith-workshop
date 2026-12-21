# Verification record for `Headline.lean`

20 December 2026. This document records what [`Headline.lean`](../Headline.lean) states, what
it assumes, how to check it, and which checks were run on that date.

Later note, 21 December 2026. The checks below were run before the port to the module system,
against Tau Ceti at its tag `main-2026-12-01`. The checks of the ported files, against a fork of
Tau Ceti with one proof changed, are in
[`replay-check/README.md`](../../../replay-check/README.md). The two records concern different
checkers. Those used here replay the compiled module (`leanchecker-paranoid`) or are `con-leche`
and `nanoda` on an export; the proof that record is about is costly only for Lean's own kernel
replaying an export (`leanchecker --from-export`, which `lake comparator` runs). `con-ron`, not
run here, has since accepted an export of the same theorems against the fork. The counts of
modules here are those of the closure of `Headline.lean` before the port, 1,857 of this package.
The 100 modules that fix a build order bring that closure to 1,957, and the entry in
`TauTrack/BSDFamilies` adds its own eight files, 1,965 in all
([inventory](../../BSDFamilies/inventory.md)).

## 1. The statements

Let E be one of 17a1, 73a1, 89b1, 113a1, of prime conductor N. Let q ≡ 3 (mod 4) be a prime
with N not a square modulo q, let W be the quadratic twist of E by −q, let A be the workshop's
amplitude at −q and B = |A/2|. In the Lean statements W is `E.quadraticTwistOf t n` with
t² − 4n = −q, and Ш(W) is `FormalConjectures.tateShafarevich W.toAffine`, the group that appears
in `FormalConjectures.StrongBSD`.

**With no hypotheses** (`unconditional17`, `unconditional73`, `unconditional89`,
`unconditional113`, each giving `Unconditional W B`). For every member W:

* W(ℚ) has exactly two points, and rank 0;
* the weak Birch and Swinnerton-Dyer conjecture holds for W;
* L(W, 1)/Ω_W = B², and B is odd;
* Ш(W) is finite of odd order;
* the strong Birch and Swinnerton-Dyer conjecture holds for W if and only if #Ш(W) = B².

**With four statements from the literature as hypotheses** (`cited73`, `cited89`, `cited113`
for q ≥ 5; `cited17` for q ≡ 7 (mod 8); `cited17_of_ordinary` for q ≥ 5 with 17a1 ordinary at
q; each giving `UnderCited N W B`). If `Cited` holds, then for every such member W:

* #Ш(W) divides B², and B²/#Ш(W) is a power of N;
* the strong Birch and Swinnerton-Dyer conjecture holds for W if and only if
  v_N(#Ш(W)) = 2 v_N(B);
* if N ∤ B, then #Ш(W) = B² and the strong Birch and Swinnerton-Dyer conjecture holds for W.

**Members with evaluated amplitudes.** Each theorem assumes the statements listed and no
others.

| Theorem | W | B | Hypotheses | Conclusion |
|---|---|---:|---|---|
| `member17_7` | 17a1 twisted by −7 | 1 | `KatoBound`, `AdditiveTwistFormula` | #Ш(W) = 1, strong BSD for W |
| `member89_23` | 89b1 twisted by −23 | 3 | `KatoBound`, `AdditiveTwistFormula`, `OrdinaryFormula` | #Ш(W) = 9, strong BSD for W |
| `member17_139` | 17a1 twisted by −139 | 3 | `KatoBound`, `AdditiveTwistFormula`, `SupersingularFormula` | #Ш(W) = 9, strong BSD for W |

[`Examples.lean`](../Examples.lean) has ten members in all, with orders 1, 9 and 25
([examples-checks.md](examples-checks.md)).

## 2. The hypotheses

`Cited` is the conjunction of four propositions defined in [`Sources.lean`](../Sources.lean).
Each is quantified over all elliptic curves over ℚ that meet the conditions of its source, and
none mentions the four families. The theorems take them as arguments. They are not axioms, and
section 4 records that the proofs use no axiom beyond Lean's three standard ones.

| Proposition | Content, in analytic rank zero | Source |
|---|---|---|
| `KatoBound` | Ш(E) is finite, and v_p(#Ш · ∏c_v) ≤ v_p(L(E,1)/Ω_E · #E(ℚ)_tors²) at an odd prime p of non-additive reduction at which the mod p representation of E is surjective | K. Kato, Astérisque 295 (2004); in the form of Theorem 8.1 of Stein–Wuthrich, Math. Comp. 82 (2013) |
| `OrdinaryFormula` | v_p(L(E,1)/Ω_E) = v_p(#Ш · ∏c_v), with no torsion term, at an odd prime p of good ordinary reduction at which the mod p representation of E is surjective, when E has a prime ℓ ≠ p of multiplicative reduction with p ∤ v_ℓ(Δ_min); Ш(E) finite is a hypothesis | Skinner–Urban, Invent. Math. 195 (2014), Theorem 2 (a) |
| `SupersingularFormula` | the same equality for W at an odd prime p, where W is the twist of a semistable curve E by a fundamental discriminant D ≠ 1 all of whose prime divisors are primes of good reduction of E, p is a prime of good reduction of E with a_p(E) = 0, and p ∤ D; Ш(W) finite is a hypothesis | Burungale–Skinner–Tian–Wan, arXiv:2409.01350v2, Corollary 10.2; a preprint |
| `AdditiveTwistFormula` | v_p(L(W,1)/Ω_W · #W(ℚ)_tors²) = v_p(#Ш · ∏c_v), with the torsion term, at a prime p ≥ 5 dividing D, for W the twist of a semistable curve E as in the row above, with E ordinary at p and the mod p representation of the twist W surjective; Ш(W) finite is a hypothesis | Banwait–Huang, arXiv:2601.16044v3, Proposition 2.9; a preprint |

The docstrings of `Sources.lean` record the conventions, the places where a Lean hypothesis is
stronger than its source's, and how two clauses of Corollary 10.2 are read. The
[README](../README.md) records which statement is used at which prime.

## 3. How to check it

From `tau-track/`:

```bash
lake exe cache get
```

```bash
lake build TauTrack.External.Headline
```

```bash
printf 'import TauTrack.External.Headline\n#print axioms TauTrack.External.cited73\n#print axioms TauTrack.External.unconditional73\n#print axioms TauTrack.External.member17_7\n' | lake env lean --stdin
```

The first command fetches Mathlib's compiled files. The second compiles the import closure of
`Headline.lean`: 5,417 modules of Tau Ceti and 1,857 modules of this package (645,628 lines),
for which there is no cache. Large import closures may need
`LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152`. A build from an empty build directory was
not timed for this record: the build of section 4 reused compiled files of the modules that
`Headline.lean` imports.

## 4. What was run

Lean `v4.37.0-rc1` (commit `0b77e12952ad39077d80d8bd6b66d601f225c321`), Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, Tau Ceti `0ebf08ec8a2f791cb80fa2005a6d3d923eb5a571`,
on x86-64 Linux. `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron` and `nanoda_bin`
are the binaries in the `bin` directory of the installed toolchain
`leanprover/lean4:v4.37.0-rc1`; the versions given are those the tools report. Every process ran
under a memory cap.

| Check | What it does | Result |
|---|---|---|
| `lake build TauTrack.External.Headline` | Lean elaborates the file and its kernel checks every declaration | built, 32,840 jobs, no errors |
| `#print axioms` on the fourteen theorems of `Headline.lean` | lists every axiom a proof depends on | `propext`, `Classical.choice`, `Quot.sound` for each |
| `leanchecker-paranoid TauTrack.External.Headline` | replays the declarations of the compiled module through the kernel | exit status 0, no errors |
| `leanexport` (lean4export 3.1.0) of the fourteen theorems with everything they depend on | writes the proof terms in a format that other checkers read | 3,117,326,732 bytes; three axiom records, the three above |
| `con-leche` on that export, in its default `--verified` mode | a checker for export files; its help text describes this mode as the one its soundness theorem covers | accepted 199,339 declarations |
| `nanoda` 0.4.31 on that export, with the three axioms as the only ones permitted | an implementation of the Lean kernel in Rust | exit status 0; its report: “Checked 203338 declarations with no typechecker errors, 1 pretty printer errors” |
| `upstream-check/check.sh` | compiles upstream's `BSD.lean`, with two of the files it imports replaced, and proves the statements of section 5 | all checks passed |

A fourth checker in the same directory, `con-ron`, was not run on this export. On an
export of the same kind and 2.6 GB it was stopped by the memory cap at 16 GB and again at 28 GB;
it reported no error before being stopped.

Other exports checked on the same day, with the same tools:

| Export | Theorems | SHA-256 of the export | Result |
|---|---|---|---|
| 2,631,605,252 bytes | `TauTrack.Level73.strongBSD_curve73a1`: strong BSD for 73a1, no hypotheses | `34c1aba2da2443109f625b7e90c44c5679e43edcb27da8d9872185fbb337d88e` | con-leche accepted 177,777 declarations; nanoda exit 0; `leanchecker-paranoid` exit 0 |
| 3,113,841,774 bytes | the twenty theorems of `Examples.lean` | `5c00bf867eb7aca9cc1dda082f1ccd7f81663121ac02e6d067008a6cdd31964d` | con-leche accepted 199,454 declarations; the other checkers were not run on this export |

## 5. The statement of the conjecture

`FormalConjectures.WeakBSD` and `FormalConjectures.StrongBSD` are defined in
[`BSDBridge/Statements.lean`](../../BSDBridge/Statements.lean), which restates the definitions
of [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).
The folder [`upstream-check`](../../../upstream-check/README.md) compiles upstream's
`FormalConjectures/Millennium/BSD.lean`, itself unchanged and with two of the files it imports
replaced, with this package's Lean and Mathlib, and proves in Lean that

    FormalConjectures.StrongBSD E  ↔  WeierstrassCurve.Affine.NumberField.StrongBSD E

for every elliptic curve E over a number field, with the right-hand side upstream's constant;
likewise for `WeakBSD`, the BSD quotient and the Tate–Shafarevich group. That check is run by a
script, because upstream's files and Tau Ceti cannot be imported into one module; its README
gives the reason, the two upstream files the script replaces, and the output.

## 6. Hashes

SHA-256 of the Lean sources, for comparing a checkout with the one that was checked:

```text
3eaae16506b62746edaadd892fd81c73e9c5ae1adc14c2fc6bfacf318acc9230  TauTrack/External/BaseCurves.lean
cbec8660094d27467313fc7758a43061215f2eccf93d5f8ad9754ee810350035  TauTrack/External/Criterion.lean
49be81f28bbdd66c7bd8a6cdfdb31408e875c9fa86afb85e7250af7f10cc8914  TauTrack/External/ExampleAmplitudes.lean
187adb320c3d5ac59ad52d72254eef5967d004791a43c955e7c45b7e192df194  TauTrack/External/Examples.lean
134b21dbd6da5b4d4b970c8d8244d1ea676fd57f9775056c81d6869d789234af  TauTrack/External/ExampleTraces.lean
9a091cdc833b6990e5c8fca915a8ae418f5fc86607ba9e825c55b8022e9195b2  TauTrack/External/Headline.lean
123fc57d005676ee7208fc02dc0d98ce50d9a1fcc063159a95b930da71564a98  TauTrack/External/Ordinary.lean
0a8a0eabc58a2f449e8980403a622dde080180e46bf4a4e52a375d0979df123a  TauTrack/External/PrimeCases.lean
54e8b7b4ad799a5f1542f0444503be1ef8d2d906751cba69fcfc05ed06896831  TauTrack/External/Progression.lean
84aa7bd6b02be9b79e617047dab5617530c9cc1be52052532790fc9d82b658f6  TauTrack/External/Reduction.lean
b99c4d00d927b674473f11f6d19b8c961df2b64e082bac0b8490b5a811b6c53d  TauTrack/External/Sources.lean
28265889974cff84917277537f09f7b954353c24b4a691c1ae295439ea1a50db  TauTrack/External/Statement.lean
87ab04827118de211b4aa5a3d5dc481cf1de5c1fffdea9bc3ad653775e432743  TauTrack/External/UnitCases.lean
c4f704539cba588ef66cc85401af225b0e9a19581f9a267117501a3a2af14c10  TauTrack/External/Vocabulary.lean
f4f56235cf05a748f93074a9d1e5c3c722961037c436371125d57b2f0fcdaf10  TauTrack/BSDBridge/Statements.lean
9622b48263717c024afe5c04ce19645be179c9703d596f77a57fd2666088da94  upstream-check/Bridge.lean
23359c3ae96dbe0fa9ff8f1bdbaabf31c6304457fb52899b3b3e925bcc56d733  upstream-check/check.sh
```

SHA-256 of the compiled `.olean` files produced by `lake build`, under
`.lake/build/lib/lean/`:

```text
c255596687f5ed549f4bb82292bbb81863e1dc00b0e3f34edd9eba8319002cf1  TauTrack/External/BaseCurves.olean
2b277850eb4ad4077455be404dd88b1a860270e3b1ea6334a457ea9b45885f26  TauTrack/External/Criterion.olean
c444a3eadf3128ff5a2e9eecbe2ace2bf30be98c6fc63d109ec3b4a77ad860b2  TauTrack/External/ExampleAmplitudes.olean
4f6186241cddb63448411ffa40241829eb03e6d1ea4fe9f02ec8857dacb0ed2c  TauTrack/External/Examples.olean
df52aff8cac14aab9e0dfd88c96a2670f232739bad3b0438fb29431c315909ad  TauTrack/External/ExampleTraces.olean
900ea20f9c739fa9055ec863e5b6494eed23d6611886e76ed916c72671ea34fd  TauTrack/External/Headline.olean
7e1175852f7f05f29fb7ad09b599bb89386e6baa3158bb2ccc29213ecb14ac53  TauTrack/External/Ordinary.olean
e623365634208b3ae71a5ddf4ae8c2fba2d9d02969f87f32536d0bc2b1534586  TauTrack/External/PrimeCases.olean
8b3bb5d742f67dd150cb511cc471f60dac3f3d4234c6868b4726b53e93b224cc  TauTrack/External/Progression.olean
773262be7e45c92a47ab96e192454e4443fb140e3edf62ddd8dd5297b50de3bd  TauTrack/External/Reduction.olean
f80343925d71d0f1efcb7e0a1a8fd23faa741b0f2b94dd81b13bfde0b00443ad  TauTrack/External/Sources.olean
826403d565d9aa4bfe74ca7d639690097f714bc6a8b2c163f3241edf8a08a9a1  TauTrack/External/Statement.olean
60fbd3983b6bb1e1da961fd139072f62228318147af040227f7dffa93d6cd36a  TauTrack/External/UnitCases.olean
83050b591d6cbd69a4473865ebcb7bf47e5b4832fc15d7905c248d76a70aa00a  TauTrack/External/Vocabulary.olean
0527b20b47d69a951e8c2e64bbc48c53a90827bdb4468045edf264b59a56c8ce  TauTrack/BSDBridge/Statements.olean
```

SHA-256 of the export of the fourteen theorems of `Headline.lean`:
`f4b8a936145b0df6326f0f32c1bd894dc47b808cda0609aedb1fb2c9d64fcf99`.

For five modules of this folder, a second compilation in another checkout on the same machine
gave byte-identical `.olean` files. Whether another machine gives the same bytes was not
tested.

## 7. What these checks do not cover

* The four statements of `Cited` are not proved in Lean. Two of their sources are preprints.
  Whether each Lean proposition states its source's theorem is settled by reading
  `Sources.lean` against the sources, not by a checker.
* When N divides B, `UnderCited` leaves the exponent of N in #Ш(W) open, and with it the
  strong Birch and Swinnerton-Dyer conjecture for W.
* The members with q = 3, and the members of level 17 with q ≡ 3 (mod 8) at which 17a1 is
  supersingular, are covered by the statements with no hypotheses only. Among the 444 members
  with q < 3000 these are nine.
* A checker verifies proofs. What the definitions in a statement mean is settled by reading the
  definitions. The check of section 5 covers `WeakBSD`, `StrongBSD` and the definitions behind
  them, the Tate–Shafarevich group included. It does not cover the amplitudes `amp17`, `amp73`,
  `amp89`, `amp113` (`Corners/ShaAmplitude`); Tau Ceti's `quadraticTwistOf`, `LFunction` and
  `minimalRealPeriod`, which the field `central` of `Unconditional` uses; or the notions in which
  the four cited propositions are stated: Tau Ceti's `sha` and `tamagawaProduct`,
  `RhoBarSurjective`, and the reduction types and trace of `Vocabulary.lean`.
* The amplitude is evaluated in Lean for the ten members of `Examples.lean`. The table of the
  members with q < 3000 in the README is computed by a script outside Lean.
