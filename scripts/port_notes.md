# Module port of the closure of `TauTrack.External.Headline` — running notes

Tooling
- `scripts/port_modules.py` — mechanical conversion (commit da3a9a60).
- `scripts/port_fix.py DECLS_TSV LOG` — reads a `lake build` log and adds imports / drops `private`
  per the table below. `DECLS_TSV` (`name<TAB>module` for every Mathlib / Tau Ceti constant reachable
  from the closure) is dumped by a Lean `run_cmd` over `env.header.moduleData[i].constNames`
  (importing every external module the closure imports); TauTrack names are indexed by regex.

## Error classes

| class | how to recognise | fix | files |
|---|---|---|---|
| (a) name from a formerly transitive import | `Unknown identifier/constant `X``, `Invalid field ... environment does not contain `X`` | `public import <module declaring X>` | see rounds |
| (b) unexposed definition body | `Expected a definition with an exposed body`, `Invalid rewrite argument ... but `f ..``, `expected type `F ..` is not an inductive type`, `Not a definitional equality`, `rfl`/`change`/`decide` failures, `simp made no progress` | `import all <module declaring f>` | see rounds |
| (c) private declaration referenced from an exposed body | `Unknown identifier `x`` where `x` is a `private` declaration of the same file | drop `private` on that declaration (name and statement unchanged) | see rounds |

## Rounds
- Round 1: 35 failing files; script applied (a)/(b)/(c) to 34 of them.

## Files left unfixed
(none yet)
