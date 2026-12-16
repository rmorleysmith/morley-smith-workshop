# Round 2: the Heegner system of 19a1 and 17a1 (tasks T005 and T007)

Written 14 Dec 2026. Read `BRIEF.md` and `README.md` first if you have not.

## Start here

Fetch and base your work on `deep/2026-12-14-part2` (or `main`, once pull request 21 is merged). Bases older
than commit `c4e0e1c` lack the files these tasks build on: `HeegnerBridge/` and the STRUCTURES entries 1.273–1.278.

## Round 1, briefly

T003 is merged (STRUCTURES 1.278):
- `StrongBSD` for 11a1, in the formulation of formal-conjectures;
- `WeakBSD` for six curves;
- the two Lean definitions of `Ш` identified over every number field.

The review found the restated definitions faithful to the upstream files, and the build and axioms clean.

## Where the Heegner work stands

Kolyvagin's theorem in the corpus takes a Heegner system as input: a term of the structure `RingClassHeegnerPoints`
(`Kolyvagin/`). At level 11 that system was built by hand. Since round 1 it is built at **every prime level N**,
for any curve whose modular parametrisation is supplied in a fixed form (`docs/HEEGNER-BRIDGE.md`; STRUCTURES
1.273, 1.275, 1.276). The ingredients are:

| Ingredient | Lean name | Status |
|---|---|---|
| Coordinates `x`, `y` of the parametrisation as functions on `ℍ` | `ModularBridge N W` (`HeegnerBridge/Bridge.lean`) | **T005** at `N = 19, 17` |
| Eichler–Shimura relation at the Kolyvagin primes | argument `hHecke` of `trace_systemPoint` | **T005** |
| Fricke relation `P ∘ w_N = ε·P + T₀` | `ModularBridge.FrickeRelation B ε` (`HeegnerBridge/SystemConj.lean`) | **T005** |
| (S1) field of definition, Galois action | `artin_smul_point` | proved, every `N` |
| (S2) norm relation | `trace_systemPoint` | proved, every `N` |
| (S3) Frobenius congruence | argument `hfrob` of `ringClassHeegnerPointsOfFricke` | **T007**, every `N` |
| (S4) complex conjugation | `conj_systemPoint` | proved, every `N` |
| (S5) the point `y_K` over `K` | `exists_yK`, `heegnerYK` | proved, every `N` |
| Non-degeneracy of the field `K` | `hnd1`; `cls_ne_cls'_of_lt` | proved for `\|D\| > 4N²`; `ℚ(√−31)` for 19 and `ℚ(√−47)` for 17 by the script |

`ringClassHeegnerPointsOfFricke` (`HeegnerBridge/SystemConj.lean`) assembles `RingClassHeegnerPoints` from these.
Two kinds of input remain:
- the per-curve data, T005;
- the level-free Frobenius congruence, T007.

The two tasks are independent and can run in parallel:
- T007 uses only `HeegnerBridge/` and `Kolyvagin/`.
- T005 uses `HeegnerBridge/Bridge.lean`, `SystemConj.lean` and the level-19/17 files in `BSDLadder/`.

## The joint target

With both tasks done, one definition closes the round, in a new file
`HeegnerBridge/Instances/HeegnerSystem19.lean`:

```lean
def ringClassHeegnerPoints19 … :
    RingClassHeegnerPoints hK hdiscr σ₀ W19 p B₁ hgood ε (heegnerYK …)
```

It takes `K = ℚ(√−31)` (or another field satisfying the Heegner hypothesis and the non-degeneracy condition), with
every argument of `ringClassHeegnerPointsOfFricke` discharged by T005 and T007. Do the same for 17a1 with
`K = ℚ(√−47)`. Whichever task finishes second writes this file. If both finish together, T005 writes it.

## After this round

So that you can see where the round leads; these steps are not part of it. Kolyvagin's theorem applied to
`ringClassHeegnerPoints19` gives the `p`-part of `Ш(19a1/K)` and the rank over `K` for each prime `p` at which:
- `ρ̄_p` is surjective (`LargeImage/`);
- the local conditions hold (`Unramified/`);
- `y_K ∉ pE(K)`.

At level 11 the corresponding steps are `Index11/ShaAllPrimes.lean`, `ShaInert*.lean` and `ShaTrivial.lean`. With
the leading coefficient `L(E,1)/Ω` (in the corpus at level 19, `BSDLadder/`), the next target is
`StrongBSD (19a1)` in the formulation of `BSDBridge/Statements.lean`, through
`strongBSD_iff_birchSwinnertonDyer_and_finite_sha`. The same holds for 17a1. Those steps will be written as
tasks once this round is in.

## Notes

- Keep `ModularBridge` and `FrickeRelation` exactly as they are. Both tasks and the assembly depend on their fields.
- Each task file lists what exists and what to read. The account `docs/HEEGNER-BRIDGE.md` comes first for both.
- If a route to a stronger or more general statement appears while you work, take it if it is cheap. Otherwise
  record it in your report: a short paragraph saying what it would give and what it needs.
- Memory cap on every build, as in `BRIEF.md`; this has no exceptions.
- Hand back one pull request per task, or one for both with a report section for each.

## Outcome (14 Dec 2026)

T005 and T007 are done (PR 23, merged into `deep/2026-12-14-part2`; recorded as `docs/STRUCTURES.md` 1.279). `ringClassHeegnerPoints19` and `ringClassHeegnerPoints17` are in `HeegnerBridge/Instances/`, with excluded sets `{2, 19}` and `{2, 17}`.
