# Ralph loop: S51, two rank ladders (points and cycles), with the eta quotient at every prime level

You are in ~/Math/formal-workshop (private). Keep the shell there. Each iteration: read the state, do ONE stage or
sub-stage (one result), verify it, commit, update the state, stop.

Read first, every iteration: `docs/S51-PROGRESS.md` (create it in stage 0). Read once: `docs/S51-PLAN.md` (the
ladders §1, the probe §2, the scan §3, the tracks E, R, T, D §4, the walls §5, the queue §6, the construction sheets
§7, the seed of the ledger §8); `docs/S48-PACKAGE.md` (what S48 built; CS1–CS5); `docs/HODGE-STATUS.md` §6; ROADMAP
rows S41, S48, S50, S51.

Status: **on the owner's word** (26 Nov 2026, evening): "So with BSD we'd be looking at pushing to a higher rank,
right? I believe we had success with this in the original corpus using the same approach, you can verify numerically
first. For Hodge, I believe the goal is the same. So anything we can add here which brings us closer to the above, is
good. Include the Eta Quotient too please yes, since it's an ingredient which might add some support to the higher
level structure of the space of cusp forms. Write the plan for the next batch, let's be optimistic and continue,
making sure not to leave any implications un-pursued, since we need to do due diligence here." The numerical check
came first: at ranks 0–3 the leading coefficients match `Ω·R·∏c_p·|Ш|/|T|²`
(`scripts/numerics/rank_ladder_probe.py`; plan §2). June found the ranks from `L`-values; the coefficients come from the
Fugue audit, and the `Ω·R` side is new (plan §2).

## Idea in one paragraph

Both conjectures say "a rank equals the order of an `L`-function at a point". For BSD: the rank of `E(ℚ)` is the
order of the zero of `L(E, s)` at the centre. For Tate's form of Hodge: the rank of the algebraic classes is the order
of the pole of `L(H^{2k}, s)` at the edge. In Deligne's diagram they are the two columns, `Ext¹` (points, extensions)
and `Hom` (cycles, Hodge classes). S48 built both at the bottom rung. S51 climbs: on the left 11a1, 37a1, 389a1,
5077a1 (ranks 0, 1, 2, 3, all of prime conductor); on the right `ρ = 2, 3, 4` on products of elliptic curves, then
codimension 2, then the Weil classes. The eta quotient `(η(z)/η(pz))^{r_p}` lives at every prime rung. Its
log-derivative is the Eisenstein series `E₂(z) − p·E₂(pz)`, and its divisor is the cuspidal group. So it governs the
torsion and the Eisenstein part of `S₂(Γ₀(p))`, and the rank lives off it.

## What is in place (scanned 26 Nov 2026; re-scan in stage 0)

- Ours, `[Lean]`: S48 (`TauTrack/S48/`: `EtaQuotient.lean`, `EtaCongruence.lean`, `BSD11.lean` with `BSDInputs11`,
  `Torsion11.lean`, `Tamagawa11.lean`, `PointExtension.lean`, `HeegnerPoints.lean`, `HeegnerInfiniteOrder.lean`,
  `MarkmanShape.lean`, `GeodesicFive.lean`); S35–S36 (`ElevenFive/`, `Manin/`); S41 (poles of `L(H⁴)`); S43 (the four curves); S47
  (`endoGraph`, Lefschetz against Hodge).
- TauCeti (pin `522d48f`): `MordellWeil/` (`FinitelyGenerated.lean`, `RankBound.lean`, `Regulator/`,
  `WorkedExamples/X3SubXAddOne/` (an exact rank by 2-descent), `WorkedExamples/Curve37a1.lean`); `CanonicalHeight/`;
  `GaloisCohomology/Selmer/`; `EllipticCurve/BirchSwinnertonDyer/`; `RealPeriod/`;
  `ModularForms/EisensteinIdeal/CuspidalIndex.lean`; `ModularForms/ModularSymbols/`; `Geometry/Hodge/`; the
  corrected Eisenstein series `correctedE2 N`.
- Mathlib: `DedekindEta.lean` (`logDeriv_eta_eq_E2`), `Discriminant.lean`, `LFunction` of an elliptic curve.
- Not found (scan 26 Nov 2026): Heegner points beyond ours, Gross–Zagier, the modular parametrisation as a map,
  the eta multiplier for general `γ`, exterior powers of Hodge structures.

## Stages (details in `docs/S51-PLAN.md` §4, §6, §7)

0. **Sources, scan, state.** (a) Library scan for every stage below (pin and upstream `main`; the scan list: Mathlib,
   TauCeti, CFSG, Stacks, Weil); create `docs/S51-PROGRESS.md` with the stage table, the queue (plan §6) with a status
   column, components, open problems, construction sheets (plan §7), leads, and the **implications ledger** (plan §8 as
   its seed: result, implication, status, where). (b) Sources, graded in `docs/S51-SOURCES.md` (plan D3). **Regrade
   every `[memory]` of the plan** and correct the plan where a source disagrees. (c) Create `docs/S51-INPUTS.md`
   (plan D1): every named input in S41–S48, with the three checks; fill in the ones already checked
   (`docs/S48-PACKAGE.md` §6).
1. **E1, the eta quotient's log-derivative (owner's ingredient).** Lean: for every `N ≥ 1`,
   `logDeriv (z ↦ η(z)/η(Nz)) = (πi/12)(E₂(z) − N·E₂(Nz))`; at `N = 11` with the power 12,
   `logDeriv u = πi·correctedE2 11`, the arrow from the divisor `5(0) − 5(∞)` to `a(n) ≡ σ*(n) (mod 5)`.
2. **R0, the BSD ladder made convergent.** Script: canonical heights to 25 digits (Silverman 1988, or local heights);
   root numbers from the functional equation; `Ω` on both components; saturation of each basis (index 1).
3. **T0, poles count cycles.** Script: the means of `a_p(E)a_p(E′)/p` for the pairs of plan T0 (0, 1, 1, 2); `ρ` of
   the products by Frobenius at two primes, against explicit divisors.
4. **R1, rank 0 for 11a1 by 2-descent.** Lean, on TauCeti's template; then BSD for 11a1 from three inputs (modularity,
   Manin constant 1, `Ш` trivial). If the field arithmetic is out of reach: CS-R1.
5. **T1, `ρ(E × E′) = 2 + rank Hom(E, E′)`.** Lean, on complex tori; the ladder `ρ = 2, 3, 4` as Gram determinants;
   the graph of a 5-isogeny; over `ℤ`, generalising S43's `integralHodgeConjectureFor_EiEi`.
6. **E2 and E3, `Δ(z)/Δ(Nz)` and its roots.** Lean: `Δ(z)/Δ(Nz)` invariant under `Γ₀(N)`, no zero on `ℍ`, the
   order at `∞`; the root `(η(z)/η(pz))^{r_p}`, `r_p = 24/gcd(12, p − 1)`, by S48's `η²`-multiplier route (23 and 37
   first; divisor `cuspidalIndex p·((0) − (∞))`). Otherwise CS-E.
7. **E4, the Eisenstein split of `S₂(Γ₀(p))`.** Script, exact: at 11, 23, 37, 389, the Eisenstein-congruent part
   modulo `n_p` and the part of the rank-`r` curve; exact `L(E, 1)/Ω` by modular symbols (`0` at 389 as a rational
   number).
8. **R2, lower bounds.** Lean: `r ≤ finrank ℤ E(ℚ)` for 37a1, 389a1, 5077a1, by independence in
   `∏ E(𝔽_p)/2E(𝔽_p)`.
9. **R3, exact ranks.** Lean: upper bounds by 2-descent (37a1 first); with stage 8, `E(ℚ) ≅ ℤ^r`. Otherwise a
   construction sheet.
10. **T2, codimension 2 on `Eⁿ`.** Script exact (`n²(n² − 1)/12`; the CM count), Lean for small `n`; the poles of
    `L(H⁴(Eⁿ), s)` at `s = 3`.
11. **R4, the analytic half without circularity.** Lean: the functional equation at level `N` for a Fricke eigenform,
    `w = −1 ⇒ L(f, 1) = 0`; the order-of-vanishing half for 37a1 with modularity as input. Otherwise CS-L37.
12. **R5, rank two by special cycles.** Script and CS-R2: the Heegner points of 389a1 are torsion; the pair of points;
    the Gross–Kudla–Schoen cycle; Yun–Zhang; Darmon's points and S48 8(c). Graded, no claim beyond the sources.
13. **T3 and T4, beyond products of divisors.** Lean where linear algebra: the seed `P₀ = X × X̂` as a member of S47's
    family (the `SemiregularTransport` implication); Schoen's surfaces in coordinates (CS1); the sixfold wall (CS2);
    exterior powers of Hodge structures (CS5).
14. **E5, eta quotients spanning cusp forms.** Sources, then script: which `S₂(Γ₀(N))` on the ladder are spanned by
    eta quotients (Rouse–Webb); the eta products of `M₂₄` cycle shapes as the bridge to S50 (record only; S50 is not
    staged).
15. **D4, the cold review.** Fresh reviewers (subagents), given the S51 Lean statements and package draft but not the
    plan's conclusions, look for inputs that contain their conclusions, false inputs, statements weaker than their
    names, overclaims. Fix every finding; list them. Complete `docs/S51-INPUTS.md`.
16. **The package.** `docs/S51-PACKAGE.md` for the owner: the two ladders with Lean names at each rung, the eta track,
    the queue's state, the construction sheets, **the ledger with no blank row**; update `docs/HODGE-STATUS.md`;
    `docs/DICTIONARY.md` §12 (objects and morphisms: rank, Mordell–Weil group, 2-descent, Selmer group, saturation,
    regulator, root number, analytic rank, Rankin–Selberg `L`-function, Néron–Severi group, Picard number, Tate
    conjecture, eta quotient, cuspidal group, Eisenstein ideal, modular symbol, Gross–Kudla–Schoen cycle); outlines;
    ROADMAP row S51.

Lean goes in `tau-track/TauTrack/S51/`.

## Rules for every iteration

- **Objects and morphisms first.** Each entry in `S51-PROGRESS.md` opens with the objects it uses and the maps
  between them, defined in full; then the result; then one worked example with numbers; then a physical reading if
  there is one, marked as an analogy. Modern term with the old one in brackets at first use. The owner has no formal
  course in Hodge theory, abelian varieties or Galois representations.
- **The ladder line.** Each entry ends with one line each on: its rung and its twin on the other ladder (zeros at the
  centre ↔ poles at the edge; `Ext¹` ↔ `Hom`); where the eta quotient enters, if it does; the landscape (`τ`, 691,
  the level-11 form), where it applies.
- **Due diligence.** (i) A named input must not contain its conclusion, must be true as Lean states it (checked
  numerically where it can be), and gets witness lemmas; each goes in `docs/S51-INPUTS.md`. (ii) At rank `≥ 1`, no
  leading-term theorem takes the regulator, or `L^{(r)}(1)` against it, as an input. (iii) After each result, add its
  implications to the ledger in `S51-PROGRESS.md` and give each a status: pursued (where), a later stage, a
  construction sheet, or out of scope with the reason. No row stays blank.
- **One result at a time.** After each, update the queue table in `S51-PROGRESS.md`.
- **Stuck on a construction: write a construction sheet** in `S51-PROGRESS.md` (objects in our coordinates, how they
  interact, what cannot work and why, what works nearby, what is missing, what to read), then continue with the next
  stage. Leads go under "Leads", marked `[speculation]`. Park a lemma that resists two iterations in
  `docs/hard-lemmas/<name>.md`.
- **Search first.** Before any Lean, `ls` and grep Mathlib and TauCeti (and upstream `main`); reuse what exists;
  record the search.
- **Verification.** `lake build` passes in tau-track (only the Palomar `Challenge.lean` files carry `sorry`); every
  numeric claim lives in an asserting script that exits 0, listed in `docs/NUMERICS.md`. Standard library where
  possible; mpmath is allowed for high precision (run with `~/Math/Fugue/04-verify/.venv/bin/python`), and any exact
  claim is checked in integer or rational arithmetic. Floating-point claims state precision and margin. Long scripts
  run in the background with output flushed.
- **Grading.** Every claim tagged `[Lean]`, `[script]`, `[source, P]`, `[source, S]`, `[memory]` or `[hand]`. No claim
  of novelty; no claim of progress on the Hodge conjecture or on BSD. Unrefereed claims (the OpenAI CM-abelian claim,
  Engel–de Gaay Fortman–Schreieder, the Hexagon items) are cited as "claimed".
- **Outlines.** An outline in `docs/PROOF-OUTLINES.md` for each theorem proved.
- **Git.** Commit to formal-workshop only; `git add` only files you changed; end each commit message with the
  Co-Authored-By line the session specifies. Do not push without the owner's word. Never push from the ~/Math root;
  never touch l-functions-and-physics, private/, Richard/, morley-smith-formal. Leave the owner's uncommitted edit of
  `docs/RALPH-S41.md` and the untracked `docs/CATEGORY-TRANSLATION.*` and `docs/RH-PROOF-PARALLELS.md`. The
  `leanprover-community/riemann-hypothesis` repository has no licence: read statements, copy no code. A TauCeti pin
  bump is the owner's decision.
- **The shell.** End every turn with the shell in ~/Math/formal-workshop (the stop hook reads its state file by a
  relative path). Edit memory files by absolute path, without `cd`.

## Done

Done when: stages 0–3, 5 and 7 are verified; stages 4, 6 and 8–14 are done, or recorded as open with a construction
sheet; stages 15 and 16 are done, the ledger has no blank row, and row S51 of `docs/ROADMAP.md` is updated. Then
commit, and send a **short** final message that both begins and ends with exactly:
<promise>S51 LADDERS COMPLETE</promise>
(The hook reads only the last block of text, so the completing message must be short.) If the hook does not pick the
promise up after one retry, say so and stop; the owner will run `/ralph-loop:cancel-ralph`.
