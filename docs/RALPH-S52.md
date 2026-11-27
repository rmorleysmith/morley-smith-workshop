# Ralph loop: S52, our own constructions in Lean, each pushed until blocked or done

You are in ~/Math/formal-workshop (private). Keep the shell there. Each iteration: read the state, do ONE step or
sub-step (one result), verify it, commit, update the state, stop.

Read first, every iteration: `docs/S52-PROGRESS.md` (the owner's words, the steps table, the queue, the leads, the
construction sheets). Read once: `docs/S51-PACKAGE.md` (§10 has the proposal; the three tiers), the step-1 entry of
`docs/S52-PROGRESS.md` (the pattern of an entry), `tau-track/TauTrack/S52/Rank11.lean` (the pattern of a proof).

Status: **on the owner's word** (27 Nov 2026): "Yes - please continue … let's push into the unknown now to see where
our constructions can take us, but take care not to spend a long time running scripts here, since we'd like to reach
some kind of conclusion with our current reach, before opening the repo to the community"; and, relayed: "instruct the
main session to please continue onwards, using a loop if not requiring input from me".

## Idea in one paragraph

S51 climbed two ladders, mostly checking our machinery against published values by script. S52 formalises our own
constructions and pushes each until it is done or truly blocked. A wall is attempted with our own argument: step 1
replaced "the image of `E(ℚ₂)`" by a parity descent on coordinates and proved rank 0 for 11a3. A missing library
piece is not a stop: build the piece, or find the argument that avoids it.

## Steps (state in `docs/S52-PROGRESS.md`; take the first open row of its queue unless it is blocked)

1. **(b) CS-R1b.** The 5-isogeny between 11a3 and 11a1 (TauCeti's `curve11a2`) as a TauCeti `Hom`, in either
   direction; rank 0 for 11a1; discharge `BSDInputs11.rank` (S48 `BSD11.lean`), so BSD for 11a1 rests on three
   inputs. If Vélu's identity is out of reach after a real attempt, try the direct descent on 11a1 with a congruence
   argument at 11, then record the sheet.
   **(c)** `Sel₂(11a3) = 1` (the parity lemma over `ℤ₂`) and `Ш(11a3)[2] = 0` (S51 `ShaTwo.lean`'s identity).
   **(d)** The parity route on 37a1: does a congruence on coordinates replace the cut at the real place?
2. **Stage 7's modular symbols in Lean.** Manin symbols at prime level, `T₂`, the involution, the integer plus
   eigenvector; `L(E, 1)/Ω = 1/5` at 11 as a rational number, with the period map as the one named input.
3. **CS-L37.** The level-37 newform from eta quotients at a level `37m` (S51 stage 14's lead).
4. **Codimension 2 on `E⁴`** in Lean (S51 10(b) ran out of memory: a certificate decomposed by weight).
5. **The family `Fam`**: `IsPolarisedBy H (seedP Z)` for the Weil-type form, so `weil_algebraic_of_seed` fires at
   the seed.
6. **Stage 13's Lefschetz step** in Lean: the `Sp(M)`-invariants at the seed lie in the algebra of divisor classes.
7. **Euler-system pieces** (`docs/S51-PROGRESS.md`, Leads): (a) the cyclotomic norm relation; (b) `(σ − 1)D = m − N`
   in `ℤ[C_m]`; (c) the distribution relation of Siegel functions; (d) `Δ ≡ η(z)^aη(pz)^a (mod p)` for `p + 1 ∣ 24`;
   (e) the block-diagonal restriction of Siegel forms. And the owner's lead on cubes: the parity method on a `j = 0`
   curve (`x³ + y³ = n` modulo 9, or 3-descent coordinates).
8. **The package.** `docs/S52-PACKAGE.md`, written for people outside the project: what was proved (Lean names),
   how (the ideas, with pictures in words), what is open (the sheets), how the owner and the AI worked (his messages
   are in the record). Then `docs/DICTIONARY.md` entries for the new terms, and ROADMAP row S52.

Lean goes in `tau-track/TauTrack/S52/`.

## Rules for every iteration

- **Objects and morphisms first.** Each entry in `S52-PROGRESS.md` opens with the objects it uses and the maps
  between them, defined in full; then the result with its Lean names; then one worked example with numbers; then the
  picture (the owner thinks geometrically and wants "every cog"); then an analogy if there is one, marked. Modern
  term with the old one in brackets at first use.
- **Where we came from, where we are going.** Each entry has a short paragraph placing the step: what earlier work
  it rests on (the June corpus, the two rings, Siegel forms and `Φ`, `τ`, S43–S51) and what it opens.
- **The owner's words.** Any new message from the owner, direct or relayed, goes verbatim and dated under "The
  owner's words". Check `~/Math/private/ideas/IDEAS-LOG.md` and say if an idea was given before; never write to it.
- **Own constructions.** No scripted recomputation of published results. A script is allowed only as a short check
  (under two minutes), labelled *calibration*, or to find a certificate that Lean then verifies.
- **Attempt the wall.** Before a construction sheet, try our own argument: change coordinates, change the object,
  find the congruence. A sheet records the attempt: objects in our coordinates, how they interact, what failed and
  why, what works nearby, what is missing, what to read.
- **Need the owner?** If a construction, link or concept is needed from him, write the question under "Questions
  for the owner" in `S52-PROGRESS.md`, take the next open step, and say so in the iteration's last line.
- **Due diligence.** A named input must not contain its conclusion, must be true as Lean states it, and gets witness
  lemmas. After each result, add its implications to the S52 ledger with a status; no row stays blank.
- **Search first.** Before any Lean, grep Mathlib and TauCeti; reuse what exists; record the search.
- **Verification.** `lake build` passes in tau-track, run as
  `systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 lake build`; no `sorry`, `axiom` or
  `native_decide` in `TauTrack/S52/`; `#print axioms` shows the standard three.
- **Grading.** `[Lean]`, `[script]`, `[source, P]`, `[source, S]`, `[memory]`, `[hand]`, `[speculation]`. No claim of
  novelty; no claim of progress on the Hodge conjecture or on BSD. Unrefereed claims are cited as "claimed".
- **Outlines.** An outline in `docs/PROOF-OUTLINES.md` for each theorem proved.
- **Git.** Commit to formal-workshop only; `git add` only files you changed; end each commit message with
  `Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>`. Do not push without the owner's word. Never push from
  the ~/Math root; never touch l-functions-and-physics, private/, Richard/, morley-smith-formal. Leave the owner's
  uncommitted edit of `docs/RALPH-S41.md` and the untracked `docs/CATEGORY-TRANSLATION.*`,
  `docs/RH-PROOF-PARALLELS.md` and `docs/TAU-BOSONS-FERMIONS.md`. The `leanprover-community/riemann-hypothesis`
  repository has no licence: read statements, copy no code. A TauCeti pin bump is the owner's decision.
- **The shell.** End every turn with the shell in ~/Math/formal-workshop (the stop hook reads its state file by a
  relative path). Edit memory files by absolute path, without `cd`.

## Done

Done when: every row of the queue in `docs/S52-PROGRESS.md` is done, or recorded as open with a construction sheet
after a real attempt; the S52 ledger has no blank row; and step 8 (the package, the dictionary, ROADMAP row S52) is
done. Then commit, and send a **short** final message that both begins and ends with exactly:
<promise>S52 CONSTRUCTIONS COMPLETE</promise>
(The hook reads only the last block of text, so the completing message must be short.) If the hook does not pick the
promise up after one retry, say so and stop; the owner will run `/ralph-loop:cancel-ralph`.
