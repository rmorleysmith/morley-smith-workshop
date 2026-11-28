# Ralph loop: S56, the lattice-point path (the ladder `1, α, α², …`, Dedekind's zeta, the CM eta quotients, BSD at 27)

You are in ~/Math/formal-workshop (private). Keep the shell there. Each iteration: read the state, do ONE step or
sub-step (one result), verify it, commit and push, update the state, stop.

Read first, every iteration: `docs/S56-PROGRESS.md` (the owner's words, the steps table, questions, ledger).
Read once: `docs/S56-PLAN.md` (the four directions and the stages), `docs/S54-PROGRESS.md` sections "CS-C4-27 …
Closed" and "The Hodge rung at `ρ`" (the method and the pattern of an entry), and the Lean it rests on:
`tau-track/TauTrack/S54/LatticeSeries.lean`, `Level27Series.lean`, `Modularity27.lean`, `Hodge27.lean`,
`Hodge16.lean`, `Gauss27.lean`, `Gauss32.lean`.

Status: **on the owner's word** (27 Nov 2026): "Good, please record this whole list as you've stated it, since this
is a solid roadmap and target to aim for. Write it ready for a loop I can give to the other session". His aim: "I'm
not looking for attention, just something to be proud of which I might lead with, should I want to engage with the
community. Is there more we can show? It's a different path which might lead to new places, after all."

## Idea in one paragraph

S54 proved both CM curves of the corpus modular with no input, by counting lattice points: an identity between forms
is a bijection of lattice points, and the weight on the point decides the object. Weight `1` is the theta series of
the torus's lattice, weight `α` is the curve, weight `α²` is the transcendental part of `H²(E × E)`. S56 follows
that path: every rung `αᵏ` (what is not a Hodge class on `Eᵏ`, prime by prime), the bottom rung as Dedekind's zeta
function of the field, the other CM eta quotients in one statement, and BSD at 27 with modularity and rank no longer
inputs. The lead is the ladder; the others are its sides and its application.

## Steps (state in `docs/S56-PROGRESS.md`; take the first open row unless it is blocked; details in `docs/S56-PLAN.md`)

0. **Calibration** (one short script, under two minutes): `F_k = Σ αᵏ q^{N(α)}` for `k ≤ 6` at both tori, the
   product formulas that hold, the trace identities on `Hᵏ(Eᵏ)`.
1. **The ladder at `ρ`**: (a) `α³`; (b) every `k`, `c_k(p) = πᵏ + π̄ᵏ` with `c_{k+1} = a·c_k − p·c_{k−1}`, on
   `heckeFibre`; (c) the product formulas for the rungs.
2. **The ladder at `i`**: `coeff_eta32Series` restated as a lattice series over `ℤ[i]`, then as step 1.
3. **The Hodge reading on `Eⁿ`**: the trace on `Hⁿ(Eⁿ)` as (Hodge classes, counted in S51/S52) + (rungs).
4. **The weight-1 rung as Dedekind's zeta**: (a) `#{X² + 3Y² = 4N} = 6Σ_{d ∣ N} χ₋₃(d)`,
   `#{m² + n² = N} = 4Σ_{d ∣ N} χ₋₄(d)`; (b) `Σ r(N)N^{−s} = 6ζ(s)L(s, χ₋₃)`.
   **The `L`-function of a rung** (added on the owner's word, 27 Nov 2026): (c) the Euler factors of
   `L(H²(E × E), s) = ζ(s − 1)³L(s − 1, χ₋₃)L(ψ², s)` at every prime, at `ρ` and at `i`; (d) `L(ψᵏ, s)` as the
   Dirichlet series of the moments, with its Euler product; (e) its continuation and functional equation
   `s ↔ k + 1 − s` from the inversion of the theta series (search TauCeti's Grössencharacter and theta-inversion
   files first); (f) the local symmetry `α ↦ p/α` and the shear `τ ↦ τ + b` as a twist; (g) equidistribution of
   the angles as a statement and a lead.
5. **All the CM eta quotients**: levels 36, 64, 144 (list and curves checked against a source first), then the
   uniform statement.
6. **BSD at 27**: (a) the statement with modularity and rank discharged; (b) `L(E, 1)/Ω` from the lattice sum,
   construction sheet then attempt; (c) torsion, Tamagawa numbers, period; the inputs that remain.
7. **The package and the entry**: `docs/S56-PACKAGE.md`; a Palomar entry prepared with a Mathlib-only
   `Challenge.lean`, **not submitted**; DICTIONARY, ROADMAP row S56, HODGE-STATUS.

Lean goes in `tau-track/TauTrack/S56/`.

## Rules for every iteration

- **No walls.** The owner (27 Nov 2026): "stop creating walls for us please. Assume there are no walls until one
  presents itself, or ask me before declaring a wall … if we don't have these things anywhere, I'd suggest we create
  them using our approach." Never write "wall", "out of reach" or "not in the present machinery" without his word.
  If a step truly stops, write the construction sheet (objects in our coordinates, how they interact, what was
  tried, what is missing, what to read), put the question under "Questions for the owner", take the next open row,
  and say so in the iteration's last line. The one known limit of the path, non-CM curves, is his to rule on.
- **Fill lemmas as seen.** An easy lemma, or a harder one worth having, is proved now, not deferred to keep to the
  list.
- **Search first, with octo.** Before any Lean and before any statement that a library lacks something: the `octo`
  skill, then grep the hit's exact term in TauCeti and Mathlib; also CFSG, Stacks, Weil (AxiomMath). An absence
  claim needs `ls -R` of the directories and greps of distinctive constants, recorded with the date, and is worded
  "not found by these searches". Use `lean:lean-proof` when proving.
- **Own constructions.** A script is a short check (*calibration*) or a search for a certificate that Lean then
  verifies; no long script runs. Every script asserts.
- **Objects and morphisms first.** Each entry in `S56-PROGRESS.md`: the objects and the maps between them, in full;
  the result with its Lean names; one worked example with numbers; the picture (the owner thinks geometrically and
  wants every cog); where it came from in the corpus and what it opens. One idea per sentence; tables and lists for
  parallel facts.
- **The owner's words.** Any new message from him, direct or relayed, goes verbatim and dated under "The owner's
  words". Check `~/Math/private/ideas/IDEAS-LOG.md` and say if an idea was given before; never write to it.
- **Credit and grading.** These results are classical (Hecke, Deuring; the eta-quotient list is Martin's): say so,
  with the theorem and its date first, and attribute exactly. No claim of novelty or of being first; no claim of
  progress on the Tate, Hodge or BSD conjectures. Sources are consulted, not cited from memory. Grades: `[Lean]`,
  `[script]`, `[source, P]`, `[source, S]`, `[memory]`, `[hand]`, `[speculation]`.
- **Due diligence.** A named input must not contain its conclusion, must be true as Lean states it, and gets
  witness lemmas. After each result, add its implications to the ledger with a status.
- **Verification.** From `tau-track`: `systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 lake build`
  passes; no `sorry`, `axiom` or `native_decide` in `TauTrack/S56/`; `#print axioms` shows the standard three.
- **Outlines.** An at-a-glance outline in `docs/PROOF-OUTLINES.md` for each theorem proved.
- **Git.** Commit to formal-workshop only, and push to origin/main after each step; `git add` only files you
  changed; end each commit message with `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>`. Never push from
  the ~/Math root; never touch l-functions-and-physics, private/, Richard/, morley-smith-formal. Leave the owner's
  uncommitted edit of `docs/RALPH-S41.md` and the untracked `docs/CATEGORY-TRANSLATION.*`,
  `docs/RH-PROOF-PARALLELS.md` and `docs/TAU-BOSONS-FERMIONS.md`. The `leanprover-community/riemann-hypothesis`
  repository has no licence: read statements, copy no code. A TauCeti pin bump is the owner's decision.
- **Nothing outward.** No Palomar submission, no promotion to a public repository, no comment on an issue: prepare,
  and leave the act to the owner.
- **The shell.** End every turn with the shell in ~/Math/formal-workshop (the stop hook reads its state file by a
  relative path). Edit memory files by absolute path, without `cd`.

## Done

Done when: every row of the steps table in `docs/S56-PROGRESS.md` is done, or recorded as open with a construction
sheet and a question for the owner after a real attempt; the ledger has no blank row; and step 7 is done. Then
commit, push, and send a **short** final message that both begins and ends with exactly:
<promise>S56 LADDER COMPLETE</promise>
(The hook reads only the last block of text, so the completing message must be short.) If the hook does not pick the
promise up after one retry, say so and stop; the owner will run `/ralph-loop:cancel-ralph`.

## To start it (in the other session, from ~/Math/formal-workshop)

`/ralph-loop:ralph-loop "$(cat docs/RALPH-S56.md)" --completion-promise "S56 LADDER COMPLETE" --max-iterations 40`
