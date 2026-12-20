# The BSD statements against `google-deepmind/formal-conjectures`

The theorems of this package about the Birch and Swinnerton-Dyer conjecture are stated with
`FormalConjectures.WeakBSD` and `FormalConjectures.StrongBSD`, which are defined in
[`TauTrack/BSDBridge/Statements.lean`](../TauTrack/BSDBridge/Statements.lean). That file restates
the definitions of
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
and does not import them. This folder checks in Lean that the restated definitions are
upstream's.

## What is proved

[`Bridge.lean`](Bridge.lean) imports upstream's `FormalConjectures/Millennium/BSD.lean` next to
`Statements.lean` and proves, for every elliptic curve `E` over a number field,

    FormalConjectures.WeakBSD E     ↔  WeierstrassCurve.Affine.NumberField.WeakBSD E
    FormalConjectures.bsdQuotient E  =  WeierstrassCurve.Affine.NumberField.bsdQuotient E
    FormalConjectures.StrongBSD E   ↔  WeierstrassCurve.Affine.NumberField.StrongBSD E

each by reflexivity. The right-hand sides are upstream's constants; upstream's statement of the
conjecture over ℚ, `WeierstrassCurve.Affine.Rat.strongBSD`, is `NumberField.StrongBSD E`. The
file proves the same for the definitions these are built from: the meromorphic continuation,
the minimal discriminant, the real, complex and global periods, the canonical height, the
regulator, the Tamagawa product, the Galois representation and the Tate–Shafarevich group. For
the three displayed theorems `#print axioms` reports `propext`, `Classical.choice` and
`Quot.sound`.

## How to run it

From `tau-track/`, with `curl` available:

```bash
./upstream-check/check.sh
```

The script takes an upstream commit as an optional argument. Its default is
`eba4bb653e77d345ced35adab1a25d20ca460701`, upstream's `main` on 20 December 2026. It builds
`TauTrack.BSDBridge.Statements` with `lake`, fetches thirteen upstream files at that commit,
compiles them with this package's Lean and Mathlib, and compiles `Bridge.lean` against them and
against the compiled `Statements.lean`. Each Lean process needs a few GB of memory. The output
on 20 December 2026, with the first sixteen characters of each file's SHA-256:

```text
0. build TauTrack.BSDBridge.Statements
   Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)
1. fetch upstream at eba4bb653e77d345ced35adab1a25d20ca460701
   185a9b7286cd5c62  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/MinimalDiscriminant.lean
   5c8a5c07e764d9e3  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/GlobalPeriod.lean
   487f68d74558d14c  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Regulator.lean
   9dc658ebbbeb8da3  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Tamagawa.lean
   f0856e4e6ec71cf4  FormalConjecturesForMathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean
   e4fc115254972e00  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/TateShafarevich.lean
   e9a26150581ce9ca  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/LocalEulerDenominator.lean
   e5a6b4b0cd42e1ad  FormalConjecturesUtil/Attributes/AMS.lean
   fe9a644de777d613  FormalConjecturesUtil/Attributes/Basic.lean
   90d8e027e145ec94  FormalConjectures/Wikipedia/HasseWeil.lean
   f4e0f5caa0f40b45  FormalConjectures/Wikipedia/EllipticCurveRank.lean
   4159fc57bff3e8cd  FormalConjectures/Millennium/BSD.lean
   3a73749a2b247a1a  FormalConjecturesUtil.lean
2a. upstream's copy of ContCohomology/Sha.lean against Mathlib's
   same code: 23 lines after removing comments, docstrings and import lines
2b. a reduced FormalConjecturesUtil.lean
   upstream's has 17 import lines
3. compile the upstream files
   ok  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/MinimalDiscriminant.lean
   ok  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/GlobalPeriod.lean
   ok  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Regulator.lean
   ok  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Tamagawa.lean
   ok  FormalConjecturesForMathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean
   ok  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/TateShafarevich.lean
   ok  FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/LocalEulerDenominator.lean
   ok  FormalConjecturesUtil/Attributes/AMS.lean
   ok  FormalConjecturesUtil/Attributes/Basic.lean
   ok  FormalConjecturesUtil.lean
   ok  FormalConjectures/Wikipedia/HasseWeil.lean  (3 statements left open by upstream with sorry)
   ok  FormalConjectures/Wikipedia/EllipticCurveRank.lean  (23 statements left open by upstream with sorry)
   ok  FormalConjectures/Millennium/BSD.lean  (4 statements left open by upstream with sorry)
4. compile Bridge.lean
   'UpstreamCheck.weakBSD_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
   'UpstreamCheck.bsdQuotient_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
   'UpstreamCheck.strongBSD_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
all checks passed at upstream commit eba4bb653e77d345ced35adab1a25d20ca460701
```

## What the script changes in the upstream files

Upstream is pinned to Lean `v4.34.1` and an older Mathlib; this package uses Lean `v4.37.0-rc1`.
Eleven of the thirteen files compile unchanged, among them the three statement files and the
six files of definitions. Two are replaced.

* **`FormalConjecturesForMathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean`.**
  This is upstream's copy of a Mathlib file that its own Mathlib does not have yet. This
  package's Mathlib has the file, and Lean does not import two declarations of one name. The
  script verifies that the two files have the same code once comments, docstrings, blank lines
  and import lines are removed, and replaces upstream's copy by an import of Mathlib's file.
* **`FormalConjecturesUtil.lean`.** Upstream's file imports all of Mathlib, all of
  `FormalConjecturesForMathlib` and eleven linters. The script replaces it by a file that imports
  all of Mathlib, the six elliptic-curve files of `FormalConjecturesForMathlib` and upstream's
  attribute file `FormalConjecturesUtil/Attributes/Basic.lean`. The rest of
  `FormalConjecturesForMathlib` and the linters are not compiled, so the upstream constants in
  the comparison are those of this reduced build.

## Why the bridge is a separate check

`lake build` does not compile `Bridge.lean`, and the modules that prove this package's theorems
do not import upstream's files. Upstream's `GlobalPeriod.lean` and Tau Ceti each declare a
constant named `WeierstrassCurve.realPeriod`, so the two cannot be imported together.
`Statements.lean` imports nothing from upstream, and from Tau Ceti only its Mordell–Weil module,
which does not declare that constant; so upstream's files can be imported next to it. The check
therefore has two parts about one compiled file: the library proves
`FormalConjectures.StrongBSD W` for a curve `W`, and the bridge proves
`FormalConjectures.StrongBSD E ↔ NumberField.StrongBSD E` for every `E`.

## The finite-generation argument

Upstream's `bsdQuotient` and `StrongBSD` take `[Module.Finite ℤ E.Point]` as an instance
argument. Upstream states the Mordell–Weil theorem as `EllipticCurveRank.mordell_weil`, with
`sorry` and a link to a formal proof. In `Bridge.lean` the instance is Tau Ceti's proof of the
Mordell–Weil theorem. `Module.Finite ℤ E.Point` is a proposition, so the statements do not
depend on which proof is supplied.

## History

`Statements.lean` was written from upstream's commit `1888ddd409b7063999cf825847611f92f786f481`,
read on 14 December 2026. Upstream's text has changed since then. The check is against the
commit named above.
