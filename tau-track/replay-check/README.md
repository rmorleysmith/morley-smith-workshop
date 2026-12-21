# Kernel replay of the export: one costly Tau Ceti proof, and a fix

`lake comparator` ends by replaying the Solution's export through Lean's kernel
(`leanchecker --from-export`). For the entry in
[`TauTrack/BSDFamilies`](../TauTrack/BSDFamilies/README.md) that stage does not fit in 34 GB of
memory with Tau Ceti at its tag `main-2026-12-01`. One declaration of Tau Ceti is responsible.
With one line of its proof replaced, the comparator accepts all twelve theorems. The project
therefore pins a fork of Tau Ceti that carries that one change
([Where the fix is carried](#where-the-fix-is-carried)).

In the table below, "upstream Tau Ceti" is the tag `main-2026-12-01`
(`0ebf08ec8a2f791cb80fa2005a6d3d923eb5a571`) and "patched Tau Ceti" is the same commit with the
patch applied.

## What was measured

All runs used Lean 4.37.0-rc1 and the tools in its toolchain, each under a `systemd` memory limit
with swap disabled. The Solution export has 3,115,824,195 bytes and 204,215 constants.

| Run | Result |
|---|---|
| `lake comparator`, upstream Tau Ceti | killed at the 30 GB limit in "Running Lean default kernel on solution" |
| `leanchecker --silent --from-export` on the Solution export, upstream Tau Ceti | killed at the 34 GB limit after 36 minutes |
| [`ReplayTrace.lean`](ReplayTrace.lean) on the same export | 4 to 5 GB up to one declaration, which does not finish |
| the same, with that declaration added as an axiom | 200,203 declarations replayed, peak 7.6 GB |
| `leanchecker --from-export`, the declaration alone, original proof ([`Original.lean`](Original.lean)) | killed at the 8 GB limit after 8.6 minutes |
| `leanchecker --from-export`, the declaration alone, patched proof ([`Patched.lean`](Patched.lean)) | accepted, 89 s, peak 1.35 GB |
| `leanchecker --from-export`, three results of the patched Tau Ceti file | accepted, 100 s, peak 1.36 GB |
| `lake comparator`, patched Tau Ceti | "Lean default kernel accepts the solution", "Your solution is okay!", exit 0, 2,265 s, peak 22.8 GB for the whole run |
| `con-ron --jobs=1` on the Solution export, patched Tau Ceti | "accepted 200207 declarations (--verified)", exit 0, 3,372 s, peak 24.6 GB |
| `con-ron --jobs=2` on the same export | killed at the 30 GB limit after 106 s |

The comparator compares the twelve statements and checks the axioms before it starts the kernel,
and stops if either fails, so both had passed in the first run as well. The comparator runs in
this table were made on an existing build; runs from a clean checkout are in
[Clean checkouts](#clean-checkouts). The export of the Solution against the
patched Tau Ceti has 3,115,833,771 bytes and SHA-256
`1b3141fa3cc16c67b4fa11e0e3abc224c3145e371e739daae34e98eb13890c1f`.

The totals in the table are counted differently by each tool: constants in the export, and
declarations in the reports of `ReplayTrace.lean` and of `con-ron`.

## The declaration

`TauCeti.ClassFieldTheory.exists_relBrInfl_eq_layerInv_eq`, a private theorem of
`TauCeti/NumberTheory/ClassFieldTheory/Brauer/MaximalUnramified.lean`: a Brauer class inflated
from the unramified extension of degree `f` of a local field is inflated from the one of degree
`g`, for `f ∣ g`, with the same invariant. Every theorem of the entry uses it, through

```text
BSDFamilies.unconditional17
TauTrack.External.unconditional17
TauTrack.Corners.InertTwists.nonvanishing17
  …
TauTrack.KolyvaginDeep.kolyvaginDeepArgument_of_ringClass
WeierstrassCurve.localTateWeilPairing
TauCeti.ClassFieldTheory.explicitH2MuEquivZMod
TauCeti.ClassFieldTheory.h2MuEquivZMod
TauCeti.ClassFieldTheory.invMap
TauCeti.ClassFieldTheory.unramifiedBrInv
  … (private)
TauCeti.ClassFieldTheory.exists_relBrInfl_eq_layerInv_eq
```

The cost is in one line of the proof. Replacing parts of the proof by `sorry`, one at a time,
gives a replay that finishes at 1.7 GB exactly when this line is among the parts replaced:

```lean
have hσ : (𝓤 g).val.comp (IsScalarTower.toAlgHom K (𝓤 f) (𝓤 g)) = (𝓤 f).val :=
  AlgHom.ext fun _ => rfl
```

Here `𝓤 f` is `TauCeti.unramifiedExtension K (SeparableClosure K) f`. That definition sits in a
`public section` without `@[expose]`, so its body is not available in a module that imports it.
When such a module is compiled the kernel settles the `rfl` without that body, and at once: the
copy of the theorem in `Original.lean` compiles in two seconds. An export carries every body, so
a replay can unfold `unramifiedExtension` at `f` and at `g`. That the replay's cost comes from
that unfolding is an inference from these two facts and from the fix below; the kernel's steps
were not traced.

## The fix

[`tauceti-maximal-unramified.patch`](tauceti-maximal-unramified.patch) applies to the file at the
tag. It adds a private lemma for arbitrary intermediate fields `S ≤ T` of an extension,
proved by the same `rfl`, now on variables, and uses it for `hσ`. No statement of Tau Ceti changes.
Two other changes did not help: rewriting the goal with `unramifiedInv_eq_layerInv` before the
last step of the proof, and proving `hσ` from `IntermediateField.coe_inclusion`.

The file's public declarations are unchanged by the patch, so Lake rebuilds that one module and
nothing that imports it.

## Where the fix is carried

`lakefile.toml` and `lake-manifest.json` name Tau Ceti at

```text
https://github.com/rmorleysmith/TauCeti
d3235ade0743031933b884809083266a5ee3f81f   (branch fix/maximal-unramified-replay)
```

which is one commit on top of the tag's commit `0ebf08ec8a2f791cb80fa2005a6d3d923eb5a571` (branch
`base/main-2026-12-01` of the fork). The commit is the patch above: one file, 13 lines added and
one removed. Everything else, including Tau Ceti's own manifest and so the Mathlib revision, is
that of the tag.

On 21 December 2026 the file on Tau Ceti's `main` was identical to the file at the tag, and the
definition of `unramifiedExtension` was unchanged, so the same patch applies there. A replay
against `main` was not run.

## Clean checkouts

Three runs of `lake comparator` started from a checkout with no build products of Tau Ceti or of
the project, on a 16-core machine under a `systemd` memory limit of 31 GB with swap disabled. The
limit was chosen for the Palomar registry's default verification worker, which has 16 cores and
32 GB (profile `palomar-namespace-16x32-v1` in the `execution-profiles.json` of its submission
repository). Mathlib's compiled files were in place beforehand, as a cache download supplies
them. All three were made on 21 December 2026.

| Run | Jobs | Result | Time | Peak |
|---|---|---|---|---|
| 1. The port without a build order; patched Tau Ceti from a local copy | 16, 16, then 6 | killed at the limit during the build after 31 and after 8 minutes; with 6 jobs "Your solution is okay!", exit 0 | 31 + 8 + 70 minutes | 30.0 GB |
| 2. Two build lanes for 79 modules; Tau Ceti fetched from the fork by Lake | 16 | "Your solution is okay!", exit 0 | 7,191 s; the build ended near 4,880 s | 26.9 GB |
| 3. Four build lanes for 112 modules; run in the entry's own repository; Tau Ceti fetched from the fork by Lake | 16 | "Your solution is okay!", exit 0 | 6,989 s; the build ended near 4,720 s | 25.7 GB |

The peak is the control group's and counts file cache. In run 3 the private memory of all
processes together, sampled every 2 s, stayed below 13.8 GB. The builds compiled 5,417 modules
of Tau Ceti and, in run 3, 1,965 of the project.

The kills in run 1 came from the project's own modules: about a hundred hold between one and
nine gigabytes each while their certificates are evaluated, and sixteen jobs started many of
them together. Run 2 passed with a first list of those modules; sampling every 2 s during it
found 33 more, three of them above 7 GB, so its pass depended on the order in which Lake happened
to start them. `scripts/build_lanes.py` now orders all 112 (see its header and
`scripts/build_lanes.tsv`).

## The second kernel

`con-ron` checks the export of the Solution against the patched Tau Ceti with one worker, at a
peak of 24.6 GB. Most of that is one declaration of Mathlib: on an export of
`WeierstrassCurve.addSubMapCoeff_condition` alone
(`Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean`, 33,310,631 bytes, 6,634
declarations) `con-ron --jobs=1` accepts in 85 s at a peak of 20.1 GB, and `leanchecker
--from-export` accepts in 2.3 s at 190 MB. With two workers the run on the full export passed
30 GB within two minutes. A trace with `--progress=1` and one worker shows
`WeierstrassCurve.addSubMapCoeff_condition._proof_1_5` as the declaration in progress when memory
rises.

## Repeating the checks

From `tau-track`, with the project built:

```bash
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd replay-check && mkdir -p out
for n in Original Patched; do
  lean -R . -DautoImplicit=false -DrelaxedAutoImplicit=false -o out/$n.olean $n.lean
done
LEAN_PATH="out:$LEAN_PATH" leanexport Original -- ReplayCheck.originalUse > out/original.ndjson
LEAN_PATH="out:$LEAN_PATH" leanexport Patched -- ReplayCheck.patchedUse > out/patched.ndjson
leanchecker --from-export out/patched.ndjson
```

Run `leanchecker --from-export out/original.ndjson` only under a memory limit.
`lean --run ReplayTrace.lean out/original.ndjson 63000` announces each declaration from the
63,000th on, and the last line printed is the declaration that does not finish.

To try the patch on an existing build of Tau Ceti at the tag, without fetching the fork, copy
that package directory to `.lake/packages-patched/TauCeti`, apply the patch there with
`patch -p1`, and put this in `.lake/package-overrides.json`:

```json
{"schemaVersion": "1.3.0",
 "packages":
 [{"type": "path", "name": "TauCeti", "dir": ".lake/packages-patched/TauCeti",
   "inherited": false, "configFile": "lakefile.toml",
   "manifestFile": "lake-manifest.json", "scope": ""}]}
```

Then `lake build TauTrack.BSDFamilies.Challenge TauTrack.BSDFamilies.Solution` and
`lake comparator --config=TauTrack/BSDFamilies/comparator.json`. Without the file Lake uses the
manifest, and so the fork.

## What this does not settle

The fix is in a fork, not in Tau Ceti. With Tau Ceti at the tag, the entry passes a comparator
run only on a machine with more memory than the replay of that proof needs (more than 34 GB; the
amount was not found).

`con-ron` with two workers was not seen to finish on this export. Whether it does within 32 GB
depends on which declarations the two workers hold at once; that was not measured. The `con-ron`
runs used the export from the existing build. An export made afterwards from the clean build of
run 3 has the same size and SHA-256, so the acceptance with one worker applies to it.
