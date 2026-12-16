# Ralph loop: machinery for S41 (flux quanta as poles; Fermat quartic model)

You are in ~/Math/formal-workshop (private). Each iteration: read the state, do ONE stage (or one
sub-stage), verify it, commit, update the state, stop.

## Goal
Build the reusable machinery behind this worked statement: for X the Fermat quartic
x⁴+y⁴+z⁴+w⁴ = 0, the pole of L(H⁴(X×X), s) at s = 3 has order 109 over ℚ, 212 over ℚ(i) and 404 over
ℚ(ζ₈). Each of those numbers must equal the number of algebraic classes we name explicitly (point
classes, Galois-averaged products of lines, the diagonal, the graph of σ: x ↦ ix). The supersymmetric
flux lattice in T⊗T is a scaled ℤ[i], and its Epstein zeta function is 4ζ_{ℚ(i)}(s) = 4ζ(s)L(s, χ₋₄).
Known input (checked 24 Nov 2026, p < 400): #X(𝔽_p) − 1 − p² = p·t(p) + a_p(η(4z)⁶) with
t = 20, 2, −4, 2 for p ≡ 1, 3, 5, 7 mod 8, so NS = 5·1 ⊕ 3χ₋₄ ⊕ 6χ₈ ⊕ 6χ₋₈.

## State
- `docs/S41-PROGRESS.md`: create it on the first iteration. It holds the stage table (stage,
  status, files, commit), open problems, and the reusable components (name, file, one-line statement).
- Read it first, every iteration. Also read docs/ROADMAP.md rows S3, S8, S15, S22, S27, S32 and S40,
  and docs/PROOF-OUTLINES.md, when the stage touches them.

## Stages (in order; split a stage if it is too big)
1. Lines on X: compute the 48 lines over ℚ(ζ₈), their intersection matrix (rank 20) and the action of
   Gal(ℚ(ζ₈)/ℚ) ≅ (ℤ/8)ˣ. Assert the character (20, 2, −4, 2) = 5·1 ⊕ 3χ₋₄ ⊕ 6χ₈ ⊕ 6χ₋₈, and assert
   agreement with point counts #X(𝔽_p) − 1 − p² − a_p(η(4z)⁶) = p·t(p) for p < 1000.
   Script: scripts/numerics/fermat_quartic_ns.py
2. Epstein zeta (S8(a), S22(b)), Lean, building on TauCeti's `LFunctions/Theta/Epstein.lean`: the
   Mellin transform of a degree-one lattice theta series; the residue at s = rank/2; then the
   instance ℤ[i] ↦ 4ζ(s)L(s, χ₋₄).
3. Hecke characters of an imaginary quadratic field K: a reusable definition; ψ for η(4z)⁶; numeric
   check a_p = ψ(π) + ψ(π̄) and a_p = 0 for inert p. Statements in Lean, numerics in Python.
4. Pole counting: a generic Lean lemma that the order of the pole at s = 1 of a product of Dirichlet
   L-functions ∏ L(s, χχ′) equals the number of pairs with χχ′ trivial (Σ m_χ m_χ̄; reuse Mathlib's
   non-vanishing of L(1, χ)). Instance: 106. The T⊗T factorisation L(ψ², s)ζ(s−2)L(χ₋₄, s−2) as an
   Euler-factor identity at every good prime (numeric for p < 2000; algebraic proof in Lean if feasible).
5. Assemble the table 109 / 212 / 404 in one asserting script with the explicit list of algebraic
   classes, and assert that the counts match.
6. Symplectic → orthogonal, Lean: Λ² of a 4-dim symplectic space gives Sp(4) → SO(3,3) fixing ω, and
   the complement of ω has signature (2,3) (joins S15(f)); the point Z = i·1₂ ∈ ℍ₂.
7. Rankin–Selberg (S27): statements with source checks; prove only what is reachable.
Do not go beyond stage 7. Kudla–Millson stays a statement in the progress file.

## Rules for every iteration
- Reusable first: general definitions (lattices, Epstein, Hecke characters, pole counting) go in
  Workshop/; the Fermat-quartic instance lives in its own file. Record each component in the progress file.
- Before writing Lean, search Mathlib, TauCeti, CFSG, Stacks and Weil (octo skill, grep); reuse what
  exists; record the search in the progress file.
- Verification: `lake build` passes; no new `sorry` unless listed under open problems; every numeric
  claim lives in an asserting script that has been run. Record failures; never hide them.
- Commit to formal-workshop only, `git add` only files you changed, message ending with
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. Never push from the ~/Math root; never
  touch l-functions-and-physics, private/, Richard/. Do not push without the owner's word.
- Hard lemmas: if a lemma resists two iterations, write docs/hard-lemmas/<name>.md: the full statement,
  the definitions it needs and what was tried, self-contained (no references to other files). List it in
  the progress file as "parked for /math-proof:solo" and move to the next stage. If
  math-proof/<name>/proof.md exists, read it and use it: bring the argument into Lean or the notes and
  mark the lemma resolved.
- Add a one-line outline to docs/PROOF-OUTLINES.md for each theorem proved.
- If a lemma resists two iterations, write docs/hard-lemmas/<name>.md: the full
  statement, definitions it needs, and what was tried, self-contained (no
  references to other files). List it in S41-PROGRESS.md as "parked for
  /math-proof:solo". If DIR=math-proof/<name>/proof.md exists, read it and use
  it: import the argument into Lean or the notes, and mark the lemma resolved.

## Done
When stages 1–5 are verified and stages 6–7 are done or parked as hard lemmas, add row S41 to
docs/ROADMAP.md (summary and a pointer to the progress file), commit, and output exactly:
<promise>S41 MACHINERY COMPLETE</promise>


