# Ralph loop: S48, Hodge and BSD in tandem, by building cycles explicitly

You are in ~/Math/formal-workshop (private). Keep the shell there. Each iteration: read the state, do ONE stage or
sub-stage (one result), verify it, commit, update the state, stop.

Read first, every iteration: `docs/S48-PROGRESS.md` (create it in stage 0). Read once: `docs/S48-PLAN.md` (the plan,
with the Markman rundown §2, the probe §3, the tracks §4, the queue §5, the construction sheets §6);
`docs/S47-LIMITS.md` (the walls W1–W7); ROADMAP rows S35, S36 (the level-11 base), S47, S48.

Status: **on the owner's word** (26 Nov 2026): "I'd like to progress both of them in tandem now as I think we've shown
they are quite interlinked. The key theme I'm getting here is that we need to start creating and showing algebraic
cycles explicitly." "We'll need to start making some speculation and numerical testing into actual theorems, one at a
time." "If you're stuck on a construction, clearly state the objects we're dealing with and how they interact with
each other, so that I can research or read." And, on launching: tackle things logically; the owner is learning the
objects and morphisms alongside, as we leave well-trodden ground.

## Idea in one paragraph

A Hodge class is a map `ℤ(−p) → H^{2p}`; a rational point is an extension of `ℤ` by `H₁(E)` (Abel–Jacobi). Both
conjectures are proved where someone built the cycles from special points and a transport mechanism: Heegner points
(CM points through the modular parametrisation) and Markman's sheaves (the Abel–Jacobi curve through Orlov's
equivalence and a deformation theorem). We build explicit cycles on both sides, alternating, one theorem at a time.
The first is in hand: our level-11 Abel–Jacobi map sends the CM points for `D = −7, −8, −19` to exact points of 11a1
(`scripts/numerics/heegner_points_11a.py`). These discriminants are class-number-one (the owner's Heegner numbers of
11 Nov 2026: 7, 2, 19), which is why the points are defined over the quadratic field itself.

## What is in place (scanned 26 Nov 2026; re-scan in stage 0)

- Ours, `[Lean]`: S35–S36 (`ElevenFive/`, `Manin/Level11*.lean`, `Manin/LevelN.lean`: the order-5 point, `5L(f, 1)` a
  period, the cusp of order 5, `Λ_f` a lattice, Birch's identity, Riemann bilinear relations, Eichler–Shimura); S47
  (`TauTrack/S47/`: `endoGraph`, `reducedClass`, `stdForm_circle`, `curve_closure`, `weilClasses_circle_iff`,
  `map_ιMulti_eq_iff`, `not_isSplitSixfold_three`).
- TauCeti (pin `522d48f`): `EllipticCurve/` with `BirchSwinnertonDyer/`, `WorkedExamples.lean` (11a1 as `curve11a2`,
  37a1), `Affine/Point/InfiniteOrder.lean` (`not_isOfFinAddOrder_of_coprime`, over a Dedekind domain),
  `TorsionReduction.lean`, `QuadraticTwist/`, `CanonicalHeight/`, `MordellWeil/`, `GaloisCohomology/Selmer/`,
  `RealPeriod/`, `TateCurve/`, `Tamagawa/`; `ModularForms/ModularSymbols/`, `EisensteinIdeal/CuspidalIndex.lean`;
  `WeilDivisor/AbelJacobi/`; `LinearAlgebra/CliffordAlgebra/` (large, with `Spin/`, `Module/`, `Contraction.lean`);
  `Geometry/Hodge/Mixed/`; `RingTheory/PowerSeries/FrobeniusBasis.lean`.
- Mathlib: `QuadraticAlgebra/`, `Zsqrtd/`, `CliffordAlgebra/Contraction.lean` (`contractLeft`, `changeFormEquiv`),
  `PowerSeries/Expand.lean`, `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`.
- Not found: Heegner points, Gross–Zagier, the modular parametrisation as a map to the curve, `ℂ/Λ ≅ E(ℂ)`,
  half-integral weight forms, Fourier–Mukai, extensions of mixed Hodge structures.

## Stages (the order alternates the two sides; details in `docs/S48-PLAN.md` §4–§6)

0. **Sources and scan.** (a) Library scan for the stages below (pin and upstream `main`; the libraries of the scan
   list); create `docs/S48-PROGRESS.md` with the stage table, the queue (plan §5, with a status column), components,
   open problems, **construction sheets**, leads, the scan. (b) Sources, graded in `docs/S48-SOURCES.md`: Markman's
   ICM survey and arXiv:2502.03415 §§1–3; Schoen 1998 Prop. 10 and his 1988 method; Milne 1999 (closure of Lefschetz
   classes); pure spinors; Carlson (extensions); Buchweitz–Flenner; Gross–Zagier 1986, Gross–Kohnen–Zagier 1987,
   Zagier 1984; Bertolini–Darmon–Prasanna; Beilinson–Bloch. **Regrade every `[memory]`, `[hand]` and "summary" item of
   the plan** (§1, §2.2–§2.5, CS1–CS3) and correct the plan where a source disagrees.
1. **A1, Heegner points on 11a1 as theorems (BSD).** (a) Script: add `D = −43` (the four class-number-one fields in
   which 11 splits: 2, 7, 19, 43); the trace and the minus part; the rational points on the quadratic twists.
   (b) Lean: the points lie on the curve. (c) Lean: infinite order, by TauCeti's reduction certificate. The link
   "`= φ(τ_D)`" stays `[script]`, as a named statement.
2. **B1, the Abel–Jacobi curve class (Hodge).** Lean: `γ = Σ a_k ∧ b_k` is Hodge on `ℂ^g/(ℤ^g + Zℤ^g)` for every
   `Z ∈ ℍ_g`; Poincaré's formula as a named input; with `curve_closure`, the classes `γ^d/d!`.
3. **D2 and D1, the spinor side (Markman).** (a) Script: the secant count `m = d + 1`, `k = 1` (plan §2.4), as exact
   identities. (b) Lean: `Λ*H¹` as a Clifford module for `H¹ ⊕ (H¹)*` (wedge and contraction).
4. **A3, Hecke correspondences on `E_i × E_i` (Hodge).** Lean: the class of `T_n`, `Δ · T_n = (n + 1)r₂(n)`, the
   generating series.
5. **C1, points as extensions (both).** Lean: the mixed Hodge structure of a point of `ℂ/Λ`, and its classification by
   `z mod Λ`, on TauCeti's `MixedHodgeStructure`; the Heegner points and the 5-torsion point as examples.
6. **D3, Markman at `n = 1, 2` in our coordinates.** Script, then Lean where it is linear algebra: the two pure spinors
   of the `ℚ(i)`-structure; `ℓ ⊗ ℓ ↦` the Weil class; the Poincaré class `= reducedClass 1`; on `E_i⁴` the image of
   `P ⊗ P` against S43's Weil classes.
7. **B2 and the eta congruence (BSD, landscape).** Lean: the `q`-expansion form of
   `div (η(z)/η(11z))¹² = 5(0) − 5(∞)`; `η(z)²η(11z)² ≡ Δ (mod 11)`, so `τ(n) ≡ a_n(11a) (mod 11)`.
8. **A2, numerics (BSD).** (a) Gross–Zagier on 11a1's twists, with our `⟨f, f⟩`. (b) Heegner points on 37a1 as
   multiples of `(0, 0)` against the coefficients of the weight-3/2 form. (c) **Added 26 Nov 2026 on the owner's
   word**: geodesic periods on `X₀(11)` for `D > 0`, the real-quadratic twin of stage 1
   (`scripts/numerics/geodesic_periods_11a.py`; `P_D² = √D·L(f, 1)·L(f ⊗ χ_D, 1)`); record it, grade its sources, then
   one period in Lean through `period11`. (The running loop's copy of this brief is frozen; the stage table in
   `docs/S48-PROGRESS.md` carries this sub-stage.)
9. **C2, the Tate parameter as an extension class.** Lean; link with S47 stage 6 and `c_p = v_p(q)`.
10. **B3, genus 2.** Script, exact: `X₀(23) ⊂ J₀(23)`, the lattice, the Hecke action, Néron–Severi rank 2.
11. **Integral classes in Lean** (plan queue 8): `θ^c/c!` primitive; S43's gap 64.
12. **BSD for 11a1, conditional.** A Lean theorem against TauCeti's statement, with the inputs named (modularity,
    Manin constant 1, rank 0, Ш trivial).
13. **D4 and the comparison.** Semiregularity as a named input, and the conditional shape of Markman's theorem with
    `weilClasses_circle_iff`; the comparison of circle-invariants with type `(p, p)` if reachable.
14. **The package.** `docs/S48-PACKAGE.md` for the owner (what was built on each side, the tandem table of plan §1
    filled in with Lean names, the queue's state, the construction sheets as they now stand); update
    `docs/HODGE-STATUS.md`; `docs/DICTIONARY.md` §11 (objects and morphisms: Heegner point, modular parametrisation,
    Abel–Jacobi map, canonical height, Hecke correspondence, pure spinor, Clifford module, secant sheaf,
    Fourier–Mukai transform, semiregularity, extension of mixed Hodge structures, Selmer group, Ш, regulator, real
    period, Manin constant, Shimura curve); outlines; ROADMAP row S48.

Lean goes in `tau-track/TauTrack/S48/`.

## Rules for every iteration

- **Objects and morphisms first.** Each entry in `S48-PROGRESS.md` opens with the objects it uses and the maps
  between them, defined in full; then the result; then one worked example with numbers; then a physical reading if
  there is one, marked as an analogy. Modern term with the old one in brackets at first use. The owner has no formal
  course in Hodge theory, abelian varieties or Galois representations.
- **The tandem line.** Each entry ends with one line each on: its twin on the other side (Hodge ↔ BSD); the special
  point and the transport mechanism it uses; the four curves, the Heegner points and the split, where they apply;
  the landscape (`τ`, 691, the level-11 form), where it applies.
- **One result at a time.** After each, update the queue table in `S48-PROGRESS.md`.
- **Stuck on a construction: write a construction sheet** in `S48-PROGRESS.md` (objects in our coordinates, how they
  interact, what cannot work and why, what works nearby, what is missing, what to read), then continue with the next
  stage. Leads go under "Leads", marked `[speculation]`. Park a lemma that resists two iterations in
  `docs/hard-lemmas/<name>.md`.
- **Search first.** Before any Lean, `ls` and grep Mathlib and TauCeti (and upstream `main`); reuse what exists;
  record the search.
- **Verification.** `lake build` passes in tau-track (only the Palomar `Challenge.lean` files carry `sorry`); every
  numeric claim lives in an asserting script that exits 0, listed in `docs/NUMERICS.md`. Standard library where
  possible; mpmath is allowed for high precision (run with `~/Math/Fugue/04-verify/.venv/bin/python`), and any exact
  claim is checked in integer or rational arithmetic. Floating-point claims state precision and margin.
- **Grading.** Every claim tagged `[Lean]`, `[script]`, `[source, P]`, `[source, S]`, `[memory]` or `[hand]`. No claim
  of novelty; no claim of progress on the Hodge conjecture or on BSD. Unrefereed claims (the OpenAI CM-abelian claim,
  Engel–de Gaay Fortman–Schreieder, the Hexagon items) are cited as "claimed".
- **Outlines.** An outline in `docs/PROOF-OUTLINES.md` for each theorem proved.
- **Git.** Commit to formal-workshop only; `git add` only files you changed; end each commit message with the
  Co-Authored-By line the session specifies. Do not push without the owner's word. Never push from the ~/Math root;
  never touch l-functions-and-physics, private/, Richard/, morley-smith-formal. Leave the owner's uncommitted edit of
  `docs/RALPH-S41.md` and the untracked `docs/CATEGORY-TRANSLATION.*`. The `leanprover-community/riemann-hypothesis`
  repository has no licence: read statements, copy no code. A TauCeti pin bump is the owner's decision.
- **The shell.** End every turn with the shell in ~/Math/formal-workshop (the stop hook reads its state file by a
  relative path). Edit memory files by absolute path, without `cd`.

## Done

Done when: stages 0–6 are verified; stages 7–13 are done, or recorded as open with a construction sheet; stage 14 is
done and row S48 of `docs/ROADMAP.md` is updated. Then commit, and send a **short** final message that both begins and
ends with exactly:
<promise>S48 TANDEM COMPLETE</promise>
(The hook reads only the last block of text, so the completing message must be short.) If the hook does not pick the
promise up after one retry, say so and stop; the owner will run `/ralph-loop:cancel-ralph`.
