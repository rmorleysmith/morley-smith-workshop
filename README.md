# Morley-Smith workshop

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24966434.svg)](https://doi.org/10.5281/zenodo.24966434)

A working notebook in Lean 4: where new results are built, checked and written up before the finished ones are
promoted to [morley-smith-formal](https://github.com/rmorleysmith/morley-smith-formal). Every proof here is checked by
Lean; not every line of work here is finished.

The framework, its central objects and the method by which it is checked are set out in
[`docs/FRAMEWORK.md`](docs/FRAMEWORK.md). It began in Richard Morley-Smith's June 2026 files, kept unchanged and
timestamped in [hsln-archive](https://github.com/rmorleysmith/hsln-archive).

**A registered result.** [PALOMAR-2026-12-16-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000006&version=1), *Tunnell's congruent-number criterion
(n ≡ 3 mod 8) and explicit quaternary theta and Gram-count identities at levels 32 and 37*, was registered in the
Palomar registry on 16 December 2026 from morley-smith-formal: nine theorems, checked by the registry against a
comparator challenge with two kernels. Its proofs rest on modules built in this workshop
(`GrossZagier/TunnellCongruentNumber.lean`, `GrossZagier/OrbitalBocherer37.lean`), and
[`docs/BSD-COMBINED.md`](docs/BSD-COMBINED.md) sets out where the Birch–Swinnerton-Dyer strand stood on
20 December 2026.

## How the work is done

The questions, the links between areas and the choices of direction are Richard Morley-Smith's.
**Claude** (Anthropic, through Claude Code), **Gemini** (Google DeepMind, through Antigravity) and, from
17 December 2026, **ChatGPT** (OpenAI, through Codex) author most of the Lean and the accounts in `docs/`
under his direction. Lean checks every proof;
finished results are restated in short `Challenge.lean` files and checked by Lean's
[Comparator](https://github.com/leanprover/comparator) when they are promoted. The git history, from
27 October 2026, is the record of how the work developed; the owner's private notes are not included.

## Where to start

| If you want… | Read |
|---|---|
| the framework, its origins and the method | [`docs/FRAMEWORK.md`](docs/FRAMEWORK.md) |
| classical results reached, each with our route, the usual route and the Lean evidence | [`docs/ROUTES.md`](docs/ROUTES.md) |
| the key structures, one entry each (status, statement, classical link, Lean names) | [`docs/STRUCTURES.md`](docs/STRUCTURES.md) |
| the stages and their status | [`docs/ROADMAP.md`](docs/ROADMAP.md) |
| proof outlines at a glance | [`docs/PROOF-OUTLINES.md`](docs/PROOF-OUTLINES.md) |
| the vocabulary | [`docs/DICTIONARY.md`](docs/DICTIONARY.md) |
| the latest review of where things stand | [`docs/REVIEW-2026-12-07.md`](docs/REVIEW-2026-12-07.md) |
| what changed on 14–15 December 2026 (389a1; Tunnell's theorem for every `n`; strong BSD at conductors 11, 17, 19; 37b1) | [`docs/DEEP-RUN-2026-12-14.md`](docs/DEEP-RUN-2026-12-14.md) |
| what the next curve costs, and the general theorems that remove the cost | [`docs/SCALING-UP.md`](docs/SCALING-UP.md) |
| the state of the repository on 17 December 2026: what is proved, what is conditional, how the parts fit | [`docs/HANDOVER-2026-12-17.md`](docs/HANDOVER-2026-12-17.md) |
| the conjecture relating the Siegel–metaplectic datum to the Birch–Swinnerton-Dyer formula, and its proved equivalence with BSD and finiteness of `Ш` | [`SiegelMetaplecticBSD.lean`](tau-track/TauTrack/GrossZagier/SiegelMetaplecticBSD.lean) |
| the inert twists of 17a1, 73a1, 89b1 and 113a1: strong BSD as a statement about the order of `Ш` | [`docs/INERT-TWISTS.md`](docs/INERT-TWISTS.md) |
| `Ш` over the Hilbert class field (17–20 December 2026): class-field points, the theta module, the cyclic pairing, transverse derivatives | [`docs/CLASS-FIELD-POINTS.md`](docs/CLASS-FIELD-POINTS.md), [`docs/THETA-MODULE.md`](docs/THETA-MODULE.md), [`docs/CYCLIC-PAIRING.md`](docs/CYCLIC-PAIRING.md), [`docs/A2-TRANSVERSE.md`](docs/A2-TRANSVERSE.md) |
| the Birch–Swinnerton-Dyer statements here set beside OpenAI's release of 20 December 2026: the three clauses, the gaps on each side, and the combined statements | [`docs/BSD-COMBINED.md`](docs/BSD-COMBINED.md) |
| where the method comes from: the June 2026 files (a function on a lattice, composition by product, a twisted pair and its torsion, and the Birch–Swinnerton-Dyer conjecture stated on an abstract package of L-data) and their later forms | [`docs/JUNE-THREAD.md`](docs/JUNE-THREAD.md) |
| the order in which the work was done: every Lean directory and every document by the date it first appeared | [`docs/TIMELINE.md`](docs/TIMELINE.md) |
| the Lean | [`tau-track/TauTrack/`](tau-track/TauTrack/), one folder per stage or topic |

## Conventions

- **"Lean, standard axioms"** means proved, depending only on `propext`, `Classical.choice` and `Quot.sound`.
- **Named inputs** are hypotheses stated as `Prop`s and cited in the docstring (for example the Riemann hypothesis,
  which is only ever a hypothesis here, or the Fontaine–Laffaille functor in higher rank). A named input never contains
  its conclusion, and each has a witness showing it is satisfiable.
- **Classical links.** Each entry in `STRUCTURES.md` names the classical result its route reached, where there is
  one. The prior status of the explicit quaternary identities and of the conjectures is noted in
  [morley-smith-formal](https://github.com/rmorleysmith/morley-smith-formal).
- **Stages** `S41`–`S90` are the working batches (`S41`–`S77` foundational framework, Siegel tower, Hodge/Weil classes,
  BSD ladders, and Galois/Ribet strand; `S78`–`S90` Montgomery's hexagonal minimum, Lerch's formula, Li's 1997
  derivative criterion, Barner–Weil positivity across `ζ`/`L(s,χ)`/`ζ_K`, Odlyzko–Poitou discriminant bounds,
  all-`D` Kohnen–Zagier, composite-level `N = 32` Gross heights & Tunnell's criterion, all-genera Siegel–Metaplectic
  `Φ`-tower & `SiegelNoether` moment map, Klein-quadric all-`D` orbital Böcherer, `SiegelMetaplecticBSD.lean`, and
  the S90 deep Lean consolidation). Their accounts are
  recorded in `docs/ROADMAP.md`, `docs/STRUCTURES.md`, and the `docs/S*.md` files.

## Building

The tau-track lives in its own Lake package with [Tau Ceti](https://github.com/TauCetiProject/TauCeti) pinned (Lean
`v4.37.0-rc1`, Mathlib through Tau Ceti). From `tau-track/`:

```
lake exe cache get
lake build TauTrack.<Folder>.<Module>
```

Large import closures may need `LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152`. The `Workshop/` folder holds
results in the Challenge/Solution format on Lean `v4.35.0`.

## Related repositories

- [hsln-archive](https://github.com/rmorleysmith/hsln-archive): the June 2026 files, unchanged, timestamped in Bitcoin.
- [fugue](https://github.com/rmorleysmith/fugue): the audit of those files.
- [l-functions-and-physics](https://github.com/rmorleysmith/l-functions-and-physics): notes on L-functions and physics.
- [morley-smith-formal](https://github.com/rmorleysmith/morley-smith-formal): the finished, Comparator-checked results
  (DOI [10.5281/zenodo.24966373](https://doi.org/10.5281/zenodo.24966373)).

## Cite and licence

Cite with the metadata in [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button). Every
release is archived on Zenodo: [10.5281/zenodo.24966434](https://doi.org/10.5281/zenodo.24966434) (all versions;
`v1.0.0` is [10.5281/zenodo.24966435](https://doi.org/10.5281/zenodo.24966435)). Apache 2.0 (see `LICENSE`).
