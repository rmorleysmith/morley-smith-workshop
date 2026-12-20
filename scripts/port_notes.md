# Module port of the closure of `TauTrack.External.Headline` — running notes

Tooling
- `scripts/port_modules.py` — mechanical conversion (commit da3a9a60).
- `scripts/port_fix.py DECLS_TSV LOG` — reads one round's `lake build` log and applies the fixes
  below. Run it ONCE per log (the `by rfl` rule is not idempotent). Env:
  `PORT_LAYERS=<closure --layers output>` (restricts the TauTrack index to the closure),
  `PORT_PREV_FAIL=<previous round's failing modules>` (enables the closure-gap fallback).
  `DECLS_TSV` = `name<TAB>module<TAB>def|ind|thm` for every Mathlib / Tau Ceti / core constant
  reachable from the closure, dumped by a Lean `run_cmd` over `env.header.moduleData[i].constNames`
  in a file importing every external module the closure imports (14 s, < 20 GB).
- `scripts/port_closure_gap.py [--apply] FILE..` — the modules a file saw as a plain file but no
  longer sees as a module (full transitive closure minus the public-import closure), minimised
  greedily; `--apply` adds them as private `import M` lines.

## Error classes

| class | how to recognise | fix | files (rounds 1–6) |
|---|---|---|---|
| (a) name from a formerly transitive import | `Unknown identifier/constant `X``; `Invalid field `f`: The environment does not contain `T.f`` | `public import <module declaring X>` | ~25 |
| (b) unexposed definition body | `Expected a definition with an exposed body`; `Invalid rewrite argument ... but `f ..``; `expected type `F ..` is not an inductive type`; `change`/`rfl`/`show` "not definitionally equal"; Note "definitions were not unfolded because their definition is not exposed: X ↦ n" | `import all <module declaring the definition>` (also works for core `Init.*` and for Mathlib, e.g. `import all Mathlib.Basic.Real.Basic` for casts into ℝ such as `√↑(Int.natAbs 1) = √1`) | ~40 |
| (c) private declaration referenced from an exposed body / public signature | `Unknown identifier `x`` where `x` is `private` in the same file; `failed to synthesize` where the instance is a `private instance` of the same file | drop `private` (name and statement unchanged) | 12 |
| (d) exported `rfl` theorem | `Not a definitional equality ... Note: This theorem is exported from the current module. This requires that all definitions that need to be unfolded to prove this theorem must be exposed.` (error at column 0 of the declaration) | proof `:= rfl` → `:= by rfl` (same statement; the proof is then elaborated privately, where `import all` applies). The theorem is no longer a `dsimp` rfl-lemma. | 8 |
| (e) lemma / instance / simp set / tactic extension lost | `unsolved goals` (e.g. `⊢ Nat.Prime 37` — the `norm_num` prime extension), `simp made no progress`, `failed to synthesize`, `No goals` | private `import` of the gap modules whose constants match the goal tokens; if the file fails again, the whole minimised gap (`port_closure_gap.py --apply`, 300–1000 lines) | ~20 |
| build cycle | `build cycle detected` | caused by a bad `import all TauTrack.X` (regex index); fixed by allowing only TauTrack modules in the file's old closure | — |

## Rounds
- Round 1: 35 failing files. Round 2: 24. Round 3: 635 listed (41 build cycles, fixed). Round 4: 22.
  Round 5: 20. Round 6: 13.

## Files left unfixed
(none so far)

## Proof repairs beyond imports / visibility
- `:= rfl` → `:= by rfl` (class d) in: Braiding/LatticeTheta (2), BSDLadder/Newform11 (2),
  FontaineLaffaille/WildGalois, BSDBridge/InvariantsBridge, Kolyvagin/DescentConj, S75/TateHom.
