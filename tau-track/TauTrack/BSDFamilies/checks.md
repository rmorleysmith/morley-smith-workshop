# Local proof checks and reproduction

The drafter checked the declarations against the workshop's pinned Lean
4.37.0-rc1 library. The [Challenge](Challenge.lean) and
[Definitions](Definitions.lean) are separate compilations. Their common
vocabulary is identical from the opening namespace through `UnderCited`.
[Solution](Solution.lean) has no dependency on the Challenge. The comparison
lemmas in [LocalBridges](LocalBridges.lean), [Bridges](Bridges.lean),
[Inputs](Inputs.lean) and [Results](Results.lean) are the tests for the
individual identifications. See the [lemma index](bridges.md).

## What was built

This section and the three after it record checks of 20 December 2026, made
before the workshop's port to the module system. The
[clean comparison](#clean-comparison) at the end was made after the port and
replaces the arrangement with temporary files described here.

The workshop still contained ordinary Lean files. This compiler rejects an
import of a plain file such as `TauTrack.BSDBridge.Statements` from a module.
The first four rows compiled directly. For the other four, temporary files
under `.lake` change only the module, import and section directives. All
statements, proofs and declaration names are unchanged. The committed files
use `module` throughout. After the port all eight files compile directly as
modules, in the clean comparison.

Times and peak resident set sizes were checked locally by the drafter with
warm dependency artifacts, for one file per invocation. They exclude building
dependencies, export and comparison. The three source counts include each
root and describe the import graph before the module port. The
[inventory](inventory.md) gives the current counts, including build-order imports.
The first two rows reflect the rebuild after making the four helpers public.
The remaining rows and the axiom audit record the preceding compatibility run.

| File | Mode | Seconds | Peak KiB | Tau Ceti | TauTrack | Mathlib |
|---|---|---:|---:|---:|---:|---:|
| Challenge | module | 2.00 | 2,045,508 | 0 | 1 | 3,421 |
| Definitions | module | 2.04 | 2,040,524 | 0 | 1 | 3,421 |
| Discriminants | module | 1.34 | 1,877,984 | 0 | 2 | 3,421 |
| LocalBridges | module | 1.27 | 1,937,128 | 679 | 2 | 4,125 |
| Bridges | plain | 2.99 | 5,398,160 | 5,398 | 1,194 | 8,729 |
| Inputs | plain | 1.99 | 5,384,860 | 5,398 | 1,412 | 8,729 |
| Results | plain | 1.93 | 5,477,888 | 5,417 | 1,861 | 8,729 |
| Solution | plain | 2.16 | 6,035,260 | 5,417 | 1,864 | 8,729 |

For imports alone subtract one TauTrack file from the corresponding row.
To see the corresponding counts on the current checkout, append the following
to the Python block in the inventory. The last four rows have changed.

```python
for stem in ["Challenge", "Definitions", "Discriminants", "LocalBridges", "Bridges", "Inputs", "Results", "Solution"]:
    name = "TauTrack.BSDFamilies." + stem
    print(stem, *size(name))
print("Solution imports", *size(*imports(name)))
assert "TauTrack.BSDFamilies.Challenge" not in closure(name)
```

## Local commands

Run from `tau-track` with the pinned toolchain and matching compiled project
dependencies including `TauTrack.External.Headline`. The local run reused
cached dependencies with matching sources and built missing library files
individually. Set `PACKAGES` if the dependency checkout is elsewhere.
Use a disposable build directory for this compatibility check, since the
plain artifacts have the same module names as the final ones.

```bash
set -euo pipefail
D=${PACKAGES:-"$PWD/.lake/packages"}
O="$PWD/.lake/build/lib/lean"
R="$PWD/.lake/bsd-plain"
F=TauTrack/BSDFamilies
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_PATH="$O:$(printf '%s:' "$D"/*/.lake/build/lib/lean)"
export LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152
mkdir -p "$O/$F" "$R/$F"
capped=(systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0
        /usr/bin/time -f 'wall %e s peak %M KiB')
flags=(-M 7200 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true)
for name in Challenge Definitions Discriminants LocalBridges; do
  "${capped[@]}" lean "${flags[@]}" -o "$O/$F/$name.olean" "$F/$name.lean"
done
for name in Bridges Inputs Results Solution; do
  sed -e '/^module$/d' -e 's/^public import /import /' \
      -e 's/^import all /import /' -e 's/^public section$/section/' \
      "$F/$name.lean" > "$R/$F/$name.lean"
  "${capped[@]}" lean "${flags[@]}" -R "$R" -o "$O/$F/$name.olean" "$R/$F/$name.lean"
done
```

The twelve deliberate proof holes are confined to the Challenge. The following
checks read the [actual configuration](comparator.json) and the Solution artifact.

```bash
mapfile -t names < <(python3 -c 'import json,sys
print(*json.load(open(sys.argv[1]))["theorem_names"], sep="\n")' "$F/comparator.json")
{
  echo 'import TauTrack.BSDFamilies.Solution'
  printf '#print axioms %s\n' "${names[@]}"
} | "${capped[@]}" lean "${flags[@]}" --stdin
```

All twelve declarations individually reported
`[propext, Classical.choice, Quot.sound]`. This includes the four unconditional
results, the five results under `Cited` and the three results with reduced
inputs. The four literature propositions remain arguments wherever required.
The audit took 2.46 seconds and peaked at 5,985,268 KiB.

## Earlier Comparator run

This export-based run preceded the visibility change. These exports request
the same declarations as the pinned Lake implementation in
`src/lean/lake/Lake/CLI/Check.lean` (`compareIt` and `primitiveTargets`).
The arguments in `names` come from the preceding script.

```bash
targets=(Quot Quot.mk Quot.lift Quot.ind "${names[@]}"
         propext Quot.sound Classical.choice
         Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
         Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
         String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
         optParam autoParam semiOutParam outParam)
for side in Challenge Solution; do
  "${capped[@]}" leanexport "TauTrack.BSDFamilies.$side" -- "${targets[@]}" > "$R/$side.ndjson"
done
"${capped[@]}" lake comparator --config="$F/comparator.json" \
    --challenge-from-export="$R/Challenge.ndjson" --solution-from-export="$R/Solution.ndjson"
```

[Discriminants](Discriminants.lean) reproduces the four short calculations
inside the theorem types. In the Challenge, module elaboration names them
`unconditional17._proof_1` (shared across the nine family statements),
`member17_7._proof_1`, `member89_23._proof_1` and `member17_139._proof_1`.
Plain elaboration inlined proofs and used additional instances. This caused
the first comparison to stop at `unconditional17`. The Solution now refers
explicitly to those four independently proved identities. The auxiliary-name
linter is disabled in just the two files using those names. Recheck the names
if the toolchain or the statement layout changes.

The earlier run stopped after checking the twelve target types. The identity
proof `BSDFamilies.FormalConjectures.galoisRepresentation._proof_3` referred
to a private `point_map_id'` whose name depended on the enclosing module.
Comparator exited 1 after 93.16 seconds with peak RSS 5,467,320 KiB, before
the axiom and kernel replay stages. All four helpers are now public in
[Challenge](Challenge.lean#L166) and [Definitions](Definitions.lean#L166).

Every invocation, including the separate export jobs, used the systemd limits
shown above. The Challenge and Solution exports were 538,509,619 and
3,122,607,361 bytes respectively. Exporting is a separate operation from
compiling. For the Solution export, `time` reported 148.73 s and 14,280,284
KiB peak process RSS. Process RSS includes shared file mappings and can
exceed the memory charged to an 8 GiB scope. The export succeeded with
`MemoryMax=8G` and swap disabled. The Solution compilation itself used the
smaller peak in the build table.

## Declaration comparison

After the visibility change, the drafter rebuilt Challenge and Definitions
separately. The check below compares their compiled declarations, using
the existing Discriminants and Solution artifacts for the final statements.
All 169 shared declarations matched, including the four helpers and their
proofs. The seven other supporting declarations and all twelve target
types also matched. A separate comparison with the saved pre-change
Challenge artifact confirmed that all 184 existing declaration types under
`BSDFamilies` were unchanged. This check does not replay the kernel.

```bash
"${capped[@]}" lean "${flags[@]}" --stdin <<'LEAN'
import Lean
open Lean

def constantsOf (stem : String) : IO (Std.HashMap Name ConstantInfo) := do
  let path := ".lake/build/lib/lean/TauTrack/BSDFamilies/" ++ stem ++ ".olean"
  let files := if ← System.FilePath.pathExists (path ++ ".private") then
    #[path, path ++ ".server", path ++ ".private"] else #[path]
  let data ← readModuleDataParts (files.map System.FilePath.mk)
  let mut result : Std.HashMap Name ConstantInfo := {}
  for part in data do
    for ci in part.1.constants do
      result := result.insert ci.name ci
  return result

#eval show IO Unit from do
  let lhs ← constantsOf "Challenge"
  let defs ← constantsOf "Definitions"
  let mut rhs := defs
  for stem in ["Discriminants", "Solution"] do
    for (n, ci) in ← constantsOf stem do
      rhs := rhs.insert n ci
  let cfg ← IO.FS.readFile "TauTrack/BSDFamilies/comparator.json"
  let names ← IO.ofExcept <| (Json.parse cfg).bind (·.getObjValAs? (Array String) "theorem_names")
  unless names.size == 12 do throw (IO.userError "Expected twelve targets")
  for name in names do
    let n := name.toName
    unless lhs[n]!.type == rhs[n]!.type do throw (IO.userError name)
  IO.println s!"Identical target types {names.size}"
  let mut common := 0
  let mut other := 0
  for (n, ci) in lhs do
    if (`BSDFamilies).isPrefixOf n && !names.contains n.toString then
      unless some ci == rhs[n]? do throw (IO.userError n.toString)
      if defs.contains n then common := common + 1 else other := other + 1
  for (n, ci) in defs do
    if (`BSDFamilies).isPrefixOf n then
      unless some ci == lhs[n]? do throw (IO.userError n.toString)
  for helper in [`absoluteGaloisGroup_one_toAlgHom, `absoluteGaloisGroup_mul_toAlgHom,
      `point_map_id', `continuousLinearMap_mk_apply] do
    let n := `BSDFamilies.FormalConjectures ++ helper
    unless defs.contains n && lhs.contains n do throw (IO.userError n.toString)
  IO.println s!"Identical vocabulary declarations {common}, including all four helpers"
  IO.println s!"Identical other supporting declarations {other}"
LEAN
```

## Clean comparison

After the module port, the clean check from
`tau-track` in a fresh checkout with the pinned dependencies is

```bash
lake comparator --config=TauTrack/BSDFamilies/comparator.json
```

**Clean run, 21 December 2026.** After the port, that command was run in the
entry's own repository from a checkout with no build products of Tau Ceti or
of the project (Mathlib's compiled files in place, Tau Ceti fetched by Lake
from the pinned fork), with 16 jobs under a 31 GB memory limit. It ended with
"Lean default kernel accepts the solution" and "Your solution is okay!",
exit 0, after 6,989 s. Peak memory for the control group was 25.7 GB, including
the file cache. The record of this and the two earlier clean runs is in
[`replay-check/README.md`](../../replay-check/README.md#clean-checkouts).
The registry's own verification is still required.

## Metadata and vocabulary

The metadata was checked locally by the drafter with the upstream v0.4
schema linked at the top of [formalization.yaml](formalization.yaml) and
the identical schema in the registered example repository. With the schema
saved at `$SCHEMA`, repeat the checks below.

```bash
python3 - "$SCHEMA" <<'PY'
from pathlib import Path
import json, jsonschema, sys, yaml
root = Path("TauTrack/BSDFamilies")
meta = yaml.safe_load((root / "formalization.yaml").read_text())
schema = json.loads(Path(sys.argv[1]).read_text())
jsonschema.Draft7Validator.check_schema(schema)
jsonschema.Draft7Validator(schema).validate(meta)
cfg = json.loads((root / "comparator.json").read_text())
assert cfg["permitted_axioms"] == meta["status"]["axioms"]
assert len(set(cfg["theorem_names"])) == len(cfg["theorem_names"]) == 12
a = (root / "Challenge.lean").read_text()
b = (root / "Definitions.lean").read_text()
start = "\nnamespace BSDFamilies\n"
assert a.split(start, 1)[1].split("/-! ## Compared statements")[0] == \
       b.split(start, 1)[1].rsplit("end BSDFamilies", 1)[0]
assert len(a.splitlines()) <= 1000 and len(a.encode()) <= 100 * 1024
PY
```
