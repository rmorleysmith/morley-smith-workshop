# Ralph loop: S42, from Dirichlet to Hecke, Artin and Deligne through the Epstein zeta function

You are in ~/Math/formal-workshop (private). Keep the shell there. Each iteration: read the state, do
ONE stage (or one sub-stage), verify it, commit, update the state, stop.

## Goal
Carry the S41 machinery from Dirichlet L-functions to Hecke characters, Artin representations and
Deligne's periods, on our own examples, and ground it in explicit geometry (characters, a simplicial
model, lattices). The thread: one lattice, read four ways.
- As an **Epstein zeta function** it is the partial zeta function of an ideal class; sums over the
  class group are Hecke L-functions.
- With a **harmonic polynomial** it gives Hecke characters of infinite order (ψ of η(4z)⁶).
- At integers its values are **periods** (the lemniscate constant ϖ = Γ(1/4)²/(2√(2π))).
- In the **Siegel tower** (theta series of degree g = 1, 2, 3, …) its coefficients count tuples of
  lattice vectors; degree two already sees the arithmetic of 𝒪_K.
The geometric end point is the Hodge side of S41 (404 Hodge classes on X × X) and one fourfold that is
not a product (the Fermat quartic fourfold: 960 planes, 142 Hodge classes).

Read first, every iteration: `docs/S42-PROGRESS.md` (create it in stage 0). Read once:
`docs/S42-NOTES.md` (answers, the working assumption, graded speculation), `docs/S42-EVIDENCE.md`
(numerical results, the links between them, sources), `docs/S41-PROGRESS.md`
(reusable components), and ROADMAP rows S8, S17, S20, S22, S30, S31, S40, S41 when a stage touches them.

## Known input (25 Nov 2026)
All of it is asserted by `scripts/numerics/s42_evidence.py` (standard library, ~6 s, exits 0) and
recorded with its links and sources in `docs/S42-EVIDENCE.md`. Run that script at the start of stage 0
and whenever a stage touches one of these facts; the stages below extend it and explain it, they do
not start from nothing.
- Degree-two theta of ℤ[i]: for T = (a b; b c), r(T) = #{(α, β) ∈ ℤ[i]² : Nα = a, Nβ = c, Re(αβ̄) = b}
  is 0 unless det T = d² is a square, and then equals #{α : Nα = a, α ∣ b + id} + #{α : Nα = a, α ∣ b − id}
  (one term if d = 0). No mismatch for entries ≤ 25.
- L(η(4z)⁶, 2) = ϖ²/8, L(η(4z)⁶, 1) = ϖ²/(4π) and E₄(i) = 3ϖ⁴/π⁴ to 45 digits, ϖ = π/AGM(1, √2);
  Fricke sign +1 at level 16 (from η(−1/z) = √(z/i)·η(z)).
- D = −20: r_{x²+5y²} + r_{2x²+2xy+3y²} = 2(1 ∗ χ₋₂₀), difference = 2(χ₋₄ ∗ χ₅), n ≤ 300.
- D = −23: θ_{x²+xy+6y²} − θ_{2x²+xy+3y²} = 2η(z)η(23z), n ≤ 300.
- Fermat quartic, characters a ∈ {1,2,3}^m with ∑aᵢ ≡ 0 mod 4, by ⟨a⟩ = ∑aᵢ/4: surface (m = 4) 1, 19, 1;
  fourfold (m = 6) 21, 141, 21.
- Fermat quartic fourfold Y ⊂ ℙ⁵: 960 planes x_a = ζx_b (three pairs, ζ⁴ = −1). With P·P = 7,
  P·P′ = −2 along a line, 1 at a point, 0 if disjoint, the Gram matrix has rank 142 and is positive
  definite on a basis; each row sums to 240. Gal(ℚ(ζ₈)/ℚ) acts on the span with character
  (142, 0, 42, 0) = 46·1 ⊕ 46χ₋₄ ⊕ 25χ₈ ⊕ 25χ₋₈, so the planes give 46 / 92 / 142 classes over
  ℚ / ℚ(i) / ℚ(ζ₈). For every odd p < 200,
  #Y(𝔽_p) = 1 + p + p² + p³ + p⁴ + p²(t(p) − 1) + s(p)·p·a_p(η(4z)⁶), with t = 142, 0, 42, 0 and
  s = 21, 0, 9, 0 for p ≡ 1, 3, 5, 7 mod 8.

## Stages (in order; split a stage if it is too big)
0. **Prior art and library scan.** Create `docs/S42-PROGRESS.md` (stage table, components, open
   problems, searches, sources). For every statement marked "from memory" in S42-NOTES §5, find a source
   or leave it marked. Test the working assumption of S42-NOTES §2: search for the degree-g theta series
   of 𝒪_K read as counts of factorisations (Koecher–Maass series, representation of binary forms by
   binary forms, Siegel–Weil in rank 2) and record plainly what is classical and what, if anything, is
   not found. Scan Mathlib, TauCeti (local pin and upstream `main`), AxiomMath (CFSG, Stacks, Weil, MMP),
   PNT+, `leanprover-community/riemann-hypothesis` and `Paul-Lez/HodgeConjecture` for: ideal lattices,
   partial zeta functions, class-group characters, Hecke L-functions, harmonic theta series, Jacobi
   sums, Hodge classes, intersection numbers. `ls` the directories first; no truncated greps.
1. **Ideal classes.** (a) Script `scripts/numerics/epstein_class_group.py`: the D = −20 and D = −23
   identities above, plus class numbers and reduced forms for |D| ≤ 100. (b) Lean, in
   `tau-track/TauTrack/S42/`: for an imaginary quadratic field K and a fractional ideal 𝔞, the ideal
   lattice in the mixed space, Z_𝔞(s) = ∑ N(α)^{−s}, its continuation and functional equation from
   `epsteinFEPair`, invariance under multiplication by a unit complex number and under scaling
   (`scaleLattice`), so that each class has its own functional equation s ↔ 1 − s. (c) Statement and,
   if reachable, proof: ζ_K = ∑ over classes; L(s, χ) = ∑_A χ(A)·(partial zeta) continues with a
   functional equation. Instance D = −20 in terms of Dirichlet L-functions.
2. **Symmetry is not stability.** Script `scripts/numerics/epstein_offline_zeros.py`: for
   Z(s) = ζ(s)L(s, χ₋₂₀) + L(s, χ₋₄)L(s, χ₅), locate zeros with |Im s| ≤ 100 (argument principle or
   sign changes plus Newton), assert at least one zero off the line Re s = 1/2 with a certified
   enclosure, and report the proportion on the line. Record the statements of Davenport–Heilbronn and
   Bombieri–Hejhal with sources. Note in the progress file that both summands satisfy GRH by the
   certified proof of 21 Nov 2026 (cite the Lean FRO statement), and that the sum does not.
3. **Harmonic twists.** (a) Script: for P = (x + iy)^k on ℤ[i], the Dirichlet series ∑ P(α)N(α)^{−s}
   against L(ψ^j, s) and the Hurwitz value ∑′(a + bi)^{−4} = ϖ⁴/15. (b) Lean: theta inversion with a
   harmonic polynomial (search TauCeti and S20(b) first); from it the continuation and functional
   equation of L(ψ, s) and L(ψ², s). (c) L(ψ², 3) ≠ 0: prove it from the 3–4–1 inequality for this
   character, or state it and record the exact statement in `leanprover-community/riemann-hypothesis`
   (`TateThesis/Nonvanishing.lean`, `continuation_ne_zero_of_one_le_re`) that would close it. That
   repository has no licence: read statements, copy no code.
4. **Periods.** Script `scripts/numerics/lemniscate_periods.py`, asserting to ≥ 25 digits:
   L(η(4z)⁶, 1), L(η(4z)⁶, 2) against ϖ²/(4π), ϖ²/8; the Kronecker limit of E*(i, s) at s = 1 against
   the Chowla–Selberg value of η(i); critical values of L(ψ^k, s) for small k as rational multiples of
   π^a ϖ^b (find the rationals, assert them). State Deligne's conjecture for T with its source, and the
   gamma factor read from the Hodge numbers (S40(g)).
5. **The Siegel tower of 𝒪_K.** (a) Script `scripts/numerics/siegel_tower_gauss.py`: the degree-two
   identity above for ℤ[i] and its analogue for ℤ[ρ]; the Φ operator returns r₂ and r_hex; degree
   three is supported on singular T (rank ≤ 2); the Koecher–Maass Dirichlet series of the degree-two
   coefficients compared with products of shifted ζ and ζ_K (find the identity, assert it).
   (b) Lean: the bijection behind the degree-two identity for ℤ[i], on top of `Siegel/ThetaCoeff.lean`.
   (c) Statement with source: E₈ ⊕ E₈ and D₁₆⁺ agree in degree ≤ 3 and differ in degree 4.
6. **Characters and the simplicial model of the Fermat quartic X.** (a) Lean (`decide`): the 21
   characters, their types 1, 19, 1, the action of (ℤ/4)ˣ, T = {(1,1,1,1), (3,3,3,3)}. (b) Script
   `scripts/numerics/fermat_jacobi.py`: Jacobi sums reproduce #X(𝔽_p) for p < 200 and give
   ψ(π) for p ≡ 1 mod 4 (Weil). (c) Script `scripts/numerics/pham_polyhedron.py`: the join μ₄ ∗ μ₄ ∗ μ₄
   as a simplicial complex (12, 48, 64), its integer homology (H₂ of rank 27, by Smith normal form),
   the μ₄³-action on H₂, and the integral of the holomorphic 2-form over one triangle as a Beta value;
   assert its ratio to ϖ² and compare with stage 4 (Deligne's conjecture for T, by hand).
7. **Gluing.** Script `scripts/numerics/fermat_glue.py`: the ℤ-span of the 48 lines (reuse
   `fermat_quartic_ns.py`), its discriminant and discriminant group; T and its Gram matrix (source
   first); the glue between NS and T; the lattice of integral Hodge classes in T ⊗ T inside
   H⁴(X × X, ℤ); the constant c of the flux lattice √c·ℤ[i] of S41 stage 2c; the list of classes with
   ½G·G ≤ 24. If the integral structure of T ⊗ T cannot be settled, park it with what is known.
8. **A fourfold that is not a product.** The numbers are known (above); this stage explains them.
   Script `scripts/numerics/fermat_fourfold.py`, built from part E of `s42_evidence.py`: (a) the
   derivations of P·P = 7 and P·P′ = −2 written out in the progress file and checked against a second
   method (for instance the cubic fourfold values 3 and −1, and the class of a hyperplane section as a
   sum of planes); (b) the Galois character (142, 0, 42, 0) derived a second way, from the characters a
   of μ₄⁶ of type (2,2) and their fields of definition; (c) the signs s = 21 and 9 derived from Jacobi
   sums: which of the 21 characters of type (3,1) (15 of shape (1,1,1,1,2,2), 6 of shape (1,1,1,1,1,3))
   carry ψ and which carry ψχ₈; (d) the factorisation of L(H⁴(Y), s) into Dirichlet and Hecke
   L-functions as an identity of Euler factors for p < 1000, and the table 46 / 92 / 142 = pole order at
   s = 3; (e) the discriminant of the plane lattice. Lean (`decide`): 21, 141, 21, and that every
   character of type (2,2) stays of type (2,2) under (ℤ/4)ˣ. State Shioda's and Ran's theorem with
   sources.
9. **Hodge classes in Lean.** On TauCeti's `HodgeStructure`: (a) a predicate for Hodge classes of
   type (p, p) (check the licence of `Paul-Lez/HodgeConjecture` before modelling on its `hodgeClasses`);
   (b) for the weight-one structure `siegelHodgeStructure Z`, the weight-two structure on Λ² and the
   theorem that at Z = i·1₂ the Hodge classes have rank 4 (in Plücker coordinates: v₁₂ = v₃₄,
   v₁₄ = v₂₃); (c) for a rank-2 structure of type (2,0) + (0,2) with multiplication by i, the Hodge
   classes in T ⊗ T have rank 2; (d) the count 2 + 400 + 2 = 404 from abstract Künneth pieces, with the
   geometric inputs as named hypotheses.
10. **Dictionary.** Write `docs/DICTIONARY.md`: each old term with its modern name, the definition in
   one or two lines, and our example (start from S42-NOTES §1.6; add motive, realisation,
   correspondence, Chow–Künneth projector, Tate twist, weight, conductor, infinity type, Frobenius,
   Mumford–Tate group).
Do not go beyond stage 10. Mumford–Tate, Kudla–Millson and the statement of the Hodge conjecture for
X × X stay as statements in the progress file.

## Rules for every iteration
- **One idea per stage, stated before it is used.** Each stage's entry in the progress file opens with
  the definitions it needs, in full, then the result, then one worked example with numbers, then (where
  there is one) a physical reading marked as an analogy. Use the modern term with the old one in
  brackets at first use.
- **Search first.** Before any Lean, `ls` and grep Mathlib and TauCeti (and the stage-0 list); reuse
  what exists; record the search. Lean that needs TauCeti goes in `tau-track/TauTrack/S42/`; general
  definitions first, instances in their own files.
- **Verification.** `lake build` passes in tau-track; no `sorry` unless listed under open problems;
  every numeric claim lives in an asserting script that has been run and exits 0; add each script to
  `docs/NUMERICS.md`. Scripts are standard-library Python unless a dependency is recorded there.
  Record failures; never hide them. If a "known input" above fails to reproduce, stop and report it.
- **Grading.** Every claim in the progress file is tagged: proved in Lean, asserted by script, from a
  checked source, or from memory. No claim of novelty anywhere; stage 0's findings are reported as found.
- **Hard lemmas.** If a lemma resists two iterations, write `docs/hard-lemmas/<name>.md`: the full
  statement, the definitions it needs and what was tried, self-contained (no references to other
  files). List it in `S42-PROGRESS.md` as "parked for /math-proof:solo" and move to the next stage. If
  `math-proof/<name>/proof.md` exists, read it and use it: bring the argument into Lean or the notes
  and mark the lemma resolved.
- **Outlines.** Add an outline to `docs/PROOF-OUTLINES.md` for each theorem proved.
- **Git.** Commit to formal-workshop only; `git add` only files you changed; end each message with the
  Co-Authored-By line the session specifies. Never push from the ~/Math root; never touch
  l-functions-and-physics, private/, Richard/. Do not push without the owner's word. `docs/RALPH-S41.md`
  has an uncommitted edit of the owner's: leave it.

## Done
When stages 0–8 are verified and stages 9–10 are done or parked as hard lemmas, add row S42 to
`docs/ROADMAP.md` (summary and a pointer to the progress file), commit, and begin your final message
with exactly:
<promise>S42 MACHINERY COMPLETE</promise>
