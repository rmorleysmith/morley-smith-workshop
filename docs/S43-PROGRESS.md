# S43 progress (Ralph loop; instructions in docs/RALPH-S43.md)

Started 25 Nov 2026, on TauCeti `main` (`522d48f`, Lean v4.37.0-rc1; the pin moved the same day,
commit `1830547`). Notes: `docs/S43-NOTES.md` (the objects, how they relate, the literature survey of
25 Nov, shapes of a proof).

**Grading tags.** `[Lean]` proved in Lean, no `sorry`. `[script]` asserted by a script that has been
run. `[source, P]` the paper's own text or abstract was read; `[source, S]` a later source states it.
`[memory]` from memory, not yet checked. `[hand]` computed by hand in the notes, to be asserted. No
statement here claims novelty or progress on the Hodge conjecture.

## Stages
| Stage | Status | Files | Commit |
|---|---|---|---|
| 0(a). Library scan: what exists in Lean for cycles, cycle classes, the conjecture, Mumford–Tate, Weil classes, Kuga–Satake | **done 25 Nov 2026** | this file | see git log |
| 0(b). Literature re-check: Shioda's definitions, Kang, Markman's assembly, Ramón-Marí for `X × X`, the 2026 claims, the reductions | not started | | |
| 1. The conjecture as a statement on our objects (`HodgeConjectureFor`) | not started | | |
| 2. Cycle classes of subtori; `E_i × E_i` integral Hodge in Lean | not started | | |
| 3. Hodge characters of Fermat varieties; decomposability tables | not started | | |
| 4. Cycle classes of linear subspaces by periods | not started | | |
| 5. Shioda–Inose: `T(X) = T(E_i × E_{4i})` | not started | | |
| 6. Weil classes on an abelian fourfold | not started | | |
| 7. Hodge loci at the Fermat point | not started | | |
| 8. Special cycles and theta series | not started | | |
| 9. The shape of a proof | not started | | |
| 10. Dictionary additions | not started | | |

## Stage 0(a): what exists in Lean (25 Nov 2026)

### Definitions
- A **cycle class map** sends a subvariety `Z ⊂ M` of codimension `k` to a class `[Z] ∈ H^{2k}(M)` (or
  `H_{2(d−k)}(M)` by Poincaré duality). The Hodge conjecture compares its image with the Hodge classes, so
  a formal statement needs both: cohomology carrying a Hodge structure, and the map.
- The **Mumford–Tate group** `MT(V)` of a rational Hodge structure `V` is the smallest `ℚ`-algebraic
  subgroup of `GL(V)` whose real points contain the image of the Deligne torus `𝕊 = Res_{ℂ/ℝ}𝔾_m` acting
  through the Hodge decomposition. Its invariants in tensor spaces of `V` are the Hodge classes
  `[memory, standard]`.

### Search (25 Nov 2026)
Local, full file counts (no truncation), TauCeti `main` `522d48f` and its Mathlib `31ce06e`:

| Term | TauCeti files | Mathlib files | What the hits are |
|---|---|---|---|
| `MumfordTate`, `mumfordTate` | 7 | 0 | `Geometry/Hodge/MumfordTate.lean`, `Algebra/AlgebraicGroup/DeligneTorus/MumfordTate/` (6 files) |
| `HodgeConjecture`, `hodgeConjecture` | 0 | 0 | — |
| `cycleClass` | 32 | 0 | classes in Chow groups and in Galois cohomology; none into Hodge or Betti cohomology |
| `weilClass`, "Weil class" | 1 | 0 | Weil divisor classes (`CartierDivisor/Factorial.lean`), not Weil Hodge classes |
| `Kuga`, `KugaSatake`, `Shioda`, `ShiodaInose` | 0 | 0 | — |
| `NeronSeveri`, `picardNumber`, "transcendental lattice" | 0 | 0 | — |
| "Noether–Lefschetz", "special cycle", "absolutely Hodge", "Lefschetz (1,1)" | 0 | 0 | — |
| `Kudla` | 7 | 0 | Kudla's local splitting and Schwartz-space dilations, not Kudla–Millson |
| `Plücker`, `plucker` | 47 | 0 | `Topology/Grassmannian/Plucker.lean` (`pluckerMap`, injective, continuous), exterior powers, Arakelov heights of subspaces |
| `HodgeStructure` | 61 | 0 | `Geometry/Hodge/` (36 entries at `main`) |
| `AlgebraicCycle` | (Chow) | 1 | Mathlib `AlgebraicGeometry/AlgebraicCycle/Basic.lean`; TauCeti `AlgebraicGeometry/AlgebraicCycle/` (4) and `Chow/` (11): `CH_k(X)` by rational equivalence (Stacks 42.19, Fulton §1.3) |
| singular cohomology; Künneth; cup product | 166; 69; 249 | 0 | TauCeti `AlgebraicTopology/` |

`ls` of TauCeti `AlgebraicGeometry/` also shows `K3Surface/` (4 files: basic, symplectic, base change,
cyclic orbits), `AbelianVariety/` (16: Albanese, isogeny, endomorphisms, products), `IntersectionNumber/`
(16: Néron–Severi-type numerical classes, nef, exceptional curves), `Cohomology/` (coherent cohomology,
~90 files).

Remote (GitHub API, 25 Nov 2026):
- **`Paul-Lez/HodgeConjecture`** (Apache-2.0, last push 16 Oct 2026, Lean v4.35.0-rc4, Mathlib only, 461
  files). `HodgeConjecture/Statement.lean` defines `HodgeConjecture : Prop := ∀ (X : Over (Spec ℂ))
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (p : ℕ), Hdg^p(X; ℚ) ≤ algebraicCycleClassSpan X p`,
  where the algebraic span comes from a genuine fundamental class `Cycle.FundamentalClass` built through
  cohomology with supports and local homology, and `Hdg^p` from the Hodge filtration of holomorphic de Rham
  cohomology. `[source, P]`
- **`google-deepmind/formal-conjectures`:** the port is open, not merged: #5538 "state the Hodge
  conjecture" (11 Sep), #5585 "re-port HodgeConjecture at 18ff3a1" and #5609 "add lemmas from the Hodge
  conjecture project" (8 Oct); #5607 closed. `[source, P]`
- **`AxiomMath/MMP`** (Lean v4.35.0): `MMP/AlgebraicGeometry/Chow/CycleClass.lean`, a cycle class map
  `MMP.Chow.cycleClass : Z_k(X) →+ H_{2k}(X)` into singular homology for complex schemes (push-forward of
  fundamental classes, Fulton §19.1). `[source, P]`
- **`AxiomMath/Stacks`** (Lean v4.35.0; `StacksFrontier` is AI-written and unreviewed): cycle classes for
  an abstract Weil cohomology (`WeilCohomology/Concrete/CycleClass*.lean`) and in algebraic de Rham
  cohomology (`WeilDeRham/`), the Hodge filtration and Hodge cohomology with cup products and Gysin maps
  (`DeRham/HodgeFiltration/`, `DeRham/HodgeCohomology/`, `DeRham/Gysin/`). No `HodgeStructure` found by code
  search. `[source, P]`

### Results
1. **The statement of the Hodge conjecture exists in Lean** (Paul-Lez), with a real cycle class map; and a
   second, independent cycle class map exists (AxiomMath MMP, into homology). Neither is in Mathlib or
   TauCeti, and neither is merged into formal-conjectures.
2. **Neither can be imported into `tau-track`:** both are on Lean v4.35.x with their own Mathlib, `tau-track`
   is on v4.37.0-rc1 with TauCeti's Mathlib. Neither connects to TauCeti's abstract `HodgeStructure`, which
   is what our S42 Lean uses.
3. **So stage 1 takes the algebraic classes as an input** (a sublattice), as planned: the bridge from a
   scheme's cycles to a TauCeti Hodge structure is the missing piece in the whole ecosystem, not only here.
4. **TauCeti now gives us the Mumford–Tate group** (as a Hopf ideal of `O(GL_V)`, with minimality
   `le_mumfordTateHopfIdeal_iff`, closed subgroups, conjugation), but not the theorem "Hodge classes are its
   invariants"; and Chow groups `CH_k(X)` of schemes. Stage 6 may use the first; nothing in S43 needs the
   second yet.
5. **Not found anywhere:** Néron–Severi groups and Picard numbers of surfaces, transcendental lattices,
   Kuga–Satake, Shioda–Inose, Weil (Hodge) classes, absolutely Hodge classes, Noether–Lefschetz loci,
   Kudla–Millson special cycles. These stay script-level or statements in S43.
6. **Reusable for stage 2:** TauCeti's Plücker map on Grassmannians and exterior powers; our own
   `WeightTwoPlucker.lean` (S42 9(b)) already computes in Plücker coordinates on `Λ²ℤ⁴`.

### Worked example: one statement, two libraries
For `M = E_i × E_i` and `k = 1`, Paul-Lez's statement reads `Hdg^1(M; ℚ) ≤ algebraicCycleClassSpan M 1`,
with `M` a scheme over `ℂ`; proving it there would need the analytic Hodge decomposition of that scheme.
Ours (stage 2) reads `rank(span of four Plücker vectors) = rank(hodgeClasses) = 4` on the lattice `Λ²ℤ⁴`
with the Hodge structure of `Z = i·1₂`, where the cycle classes are computed, not derived from the scheme.
The two meet exactly at the missing bridge of result 3.

### Physical reading (analogy)
The ecosystem has the "field" side (Hodge structures, periods, the Mumford–Tate symmetry) and the "source"
side (cycles and their classes) in separate libraries, on different versions, like two detectors that have
not yet been calibrated against each other. The conjecture is the claim that every field configuration
allowed by the symmetry has a source; the formal libraries cannot yet even pose that comparison inside one
system.

## Reusable components
(none yet)

## Open problems
(none yet)

## Sources
See `docs/S43-NOTES.md` §3 (survey of 25 Nov 2026); stage 0(b) re-checks and grades each entry here.
