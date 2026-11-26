# Ralph loop: S46, the boundary map. Siegel's Φ operator in every degree, the Schottky form as a cusp form, and the Hodge thread through the four curves

You are in ~/Math/formal-workshop (private). Keep the shell there. Each iteration: read the state, do ONE stage (or
one sub-stage), verify it, commit, update the state, stop.

Read first, every iteration: `docs/S46-PROGRESS.md` (create it in stage 0). Read once: `docs/S46-PHI-NOTES.md` (the
owner's request and a primer on Φ), the key facts at the top of `docs/S43-PROGRESS.md` ("Four curves give
everything") and `docs/S44-PROGRESS.md` ("the split"), `docs/S44-PROGRESS.md` stage 8 (synthesis), `docs/S45-PROGRESS.md`
stages 5 and 8, `docs/DICTIONARY.md` §5 and §7, ROADMAP rows S5, S6, S18, S43–S46.

Status: **on the roadmap as S46** (owner's request of 25 Nov 2026, late: Φ as a cone over the tower of degrees,
towards a categorical description; widened 26 Nov 2026: "this should be the one which ties everything together in a
nice package … I'm certain the siegel phi operator is key. Let's continue heading in the direction of Hodge's
conjecture, can we weave in the siegel phi operator here?").

## Idea in one paragraph
A principally polarised abelian variety of dimension `g` is a point `Z` of the Siegel upper half-space `ℍ_g`
(its period matrix, up to `Sp(2g, ℤ)`). There are two ways to reach the boundary. **Splitting** sets the coupling
`Z₁₂` to 0: `Z = diag(Z₁, Z₂)` is a product `A₁ × A₂`, an interior point of `A_g` where theta series factor
(`Θ_{L}(diag(Z₁, Z₂)) = Θ_L(Z₁)Θ_L(Z₂)`, the owner's split). **Pinching** sends one diagonal entry to `i∞`:
`diag(Z′, it)`, `t → ∞`, degenerates the last elliptic factor to a nodal curve, and Siegel's operator
`(ΦF)(Z′) = lim_{t→∞} F(diag(Z′, it))` reads off a form of degree `g − 1`: restriction to the boundary stratum
`A_{g−1}` of the Satake compactification `[memory]`. In Fourier coefficients the two operations are dual: the split
sums out the off-diagonal index `M₁₂` (it pairs with `Z₁₂`), Φ keeps only the indices `M′ ⊕ 0` (`[hand]`). The
kernel of Φ is the cusp forms. The Schottky form `J = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}` is zero in degrees `≤ 3` and is born as a
cusp form in degree 4, where it vanishes exactly on the closure of the Jacobian locus (Igusa `[memory]`). By
Matsusaka–Ran `[memory]`, that locus is where the **minimal curve class** `θ^{g−1}/(g−1)!` is represented by an
effective curve. So in degree 4, `J` detects effectivity of a Hodge class, and Φ explains why nothing is detected
before degree 4. The four curves are the base case: on `E_i × E_i` the minimal class is `[E×0] + [0×E]`, the two
block curves, while `Δ` and `Γ_i` are the cross terms, `Hom(E, E)`, which a single pinch erases (`[hand]`, stage 6;
a simultaneous pinch of both factors keeps `Δ`, and `Γ_i` lives only at the CM point, which no pinch reaches). This loop proves the general Φ in Lean, makes `J` a cusp form in
Lean, places the minimal class and the four curves on that picture, and writes the package.

## What is already in Lean (searched 26 Nov 2026; re-scan in stage 0)
- `TauTrack/Siegel/` (rows S2–S5, S10, S18): `SiegelModularForm n k` in every degree (`Form.lean`); the Fourier
  expansion `F(Z) = ∑_M a(M) e^{πi⟨M, Z⟩}` with positive-semidefinite support and bounds on `Im Z ≥ c·1`
  (`FourierCoeff.lean`, `FourierExpansion.lean`, `FourierUnique.lean`); theta series of even unimodular lattices as
  forms in every degree, `thetaE8 n` (`ThetaModular.lean`); block restriction `restrictLeft` (`BlockDiagonal.lean`,
  `BlockRestriction.lean`); degree one equals Mathlib's modular forms (`DegreeOne.lean`); the graded ring
  (`GradedRing.lean`); cusp forms `IsCusp` (`CuspForm.lean`); Hodge structure of a point of `ℍ_n`
  (`Hodge.lean`).
- **Φ in degree two only** (`SiegelPhi.lean`, `SiegelPhiCusp.lean`, `SiegelPhiHom.lean`, `HeckePhi.lean`): the limit
  formula `tendsto_siegelPhi`, linearity, `ker = cusp forms`, `siegelPhi_mul`, `ΦΘ⁽²⁾_L = Θ_L`,
  `Φ(T(p)F) = (1 + p^{k−2})T_p(ΦF)`. Built on the degree-two Fourier–Jacobi expansion (`FourierJacobi.lean`).
- S44: `ProductPrinciple.lean` (the Schottky form on block sums; degree-one `Θ_{E₈}² = Θ_{D₁₆⁺}` from TauCeti's
  `ThetaSeries/RankSixteen.lean`); S45: `Systole/Split.lean` (the split in every genus), `Systole/Epstein.lean`.
- S43: `HodgeConjectureFor.lean` (`integralHodgeConjectureFor_EiEi`, the four curves), `WeilClasses.lean`,
  `Subtori.lean`.
- Not in the corpus: Φ in degree `≥ 3`; Siegel Eisenstein series (row S6, large); the Satake compactification;
  any cycle class map or Chow group statement beyond S43's lattice-level `HodgeConjectureFor`.

## Stages
0. **Sources and scan.** Grade (every `[memory]` in this file): Φ (Freitag; Klingen, *Introductory lectures on
   Siegel modular forms*; van der Geer, *Siegel modular forms and their applications*): ring homomorphism, kernel the
   cusp forms, `ΦE_k^{(g)} = E_k^{(g−1)}`, surjectivity for large even `k` (Klingen Eisenstein series); the Satake
   compactification as `Proj` of the ring of modular forms, Φ as restriction to the boundary; Igusa (1981) on the
   Schottky form; Witt/Igusa (`Θ_{E₈⊕E₈} = Θ_{D₁₆⁺}` in degree `≤ 3`); `dim S₈(Γ₄) = 1`; Poincaré's formula and the
   Matsusaka–Ran criterion; the integral Hodge conjecture for one-cycles on abelian varieties and the minimal class
   (Beckmann–de Gaay Fortman; Grabowski; Voisin); Markman 2025 (abelian fourfolds) and the role of degenerations in
   it; van Geemen 1996 and Schoen 1988/1998 (Weil classes on abelian fourfolds via theta functions and degenerations);
   Cattani–Deligne–Kaplan; the theorem of the fixed part; the boundary of unitary Shimura subvarieties; Siegel–Weil
   for the even unimodular lattices of rank 16. Re-scan Mathlib, TauCeti and the corpus (list above) for Φ, Satake,
   cusp forms, `restrictLeft`, Fourier coefficients, exterior powers of `H¹`, Hodge classes. Create
   `docs/S46-PROGRESS.md` (stage table, components, open problems, searches, sources) and record everything there.
1. **Φ in every degree** (Lean, in `TauTrack/Siegel/`, next to the degree-two files). For `F` of degree `n + 1`
   define `ΦF` of degree `n` and prove: (a) the limit formula `F(diag(Z′, it)) → (ΦF)(Z′)` as `t → ∞`, with
   `(ΦF)(Z′) = ∑_{M′} a(M′ ⊕ 0) e^{πi⟨M′, Z′⟩}` (dominated convergence over the Fourier expansion: a positive
   semidefinite `M` with `M_{nn} = 0` has last row and column 0; the other terms carry `e^{−π M_{nn} t}`);
   (b) `ΦF` is a Siegel modular form (transformation law from `restrict_smul`, holomorphy from the series or from
   `restrictLeft`, boundedness from `exists_bound_of_pos`); (c) `Φ` is linear, multiplicative, `Φ(c) = c`, and its
   kernel is `IsCusp`; (d) agreement with the degree-two `siegelPhi` through `DegreeOne`. Worked example:
   `Φ(thetaE8 2) = thetaE8 1 = E₄`. This is the hardest stage; split it, and park a resisting lemma as a hard
   lemma.
2. **Φ on theta series and the cone** (Lean). `ΦΘ_L^{(n+1)} = Θ_L^{(n)}` for every even unimodular `L` (the tuples
   with a non-zero last vector die; the lattice is positive definite). With multiplicativity this is the cone:
   the theta maps `Θ^{(n)} : (lattices, ⊕) → M_*^{(n)}` are compatible with Φ. State the categorical form (a cone
   over the inverse system `⋯ → M_*^{(n+1)} →Φ M_*^{(n)} → ⋯ → M_*^{(0)} = ℂ`, equivalently one morphism into the
   inverse limit) as a Lean statement if it costs little, else in the progress file.
3. **The Schottky form as a cusp form** (Lean). Define `J⁽ⁿ⁾ = Θ_{E₈⊕E₈}^{(n)} − Θ_{D₁₆⁺}^{(n)}` (weight 8) from the
   lattices of `ProductPrinciple.lean`. Prove `ΦJ⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾`; `J⁽¹⁾ = 0` (TauCeti); hence `J⁽²⁾` is a cusp form;
   and, under S44's named degree-3 hypothesis (`J⁽³⁾ = 0`, Witt/Igusa), **`J⁽⁴⁾` is a cusp form** (`IsCusp`). Record
   the "genus of birth": the least `g` with `Θ_A^{(g)} ≠ Θ_B^{(g)}`; for `(E₈ ⊕ E₈, D₁₆⁺)` it is 4 (`J⁽⁴⁾ ≠ 0`:
   `[script]` from S44, and a Fourier coefficient that differs, `[source]` if found, `[script]` if computable).
   Motif: "up to 3 / at 4" is "in `ker Φ` exactly from degree 4".
4. **The Fourier dictionary of the two boundary operations** (Lean where cheap, script otherwise). Φ keeps
   `a(M′ ⊕ 0)` (from stage 1); the split sums over the off-diagonal block: the coefficient of
   `e^{πi(⟨M₁, Z₁⟩ + ⟨M₂, Z₂⟩)}` in `F(diag(Z₁, Z₂))` is `∑_{M₁₂} a(M₁ M₁₂; M₁₂ᵀ M₂)` (Lean statement if the Fourier
   API allows; asserting script on `Θ_{E₈}` in degree 2: pairs of vectors counted with and without their inner
   product). For theta series, `M₁₂` is the matrix of inner products between the two blocks of vectors
   (`ThetaCoupled.lean`): the coupling `Z₁₂` sees cross inner products, the cross terms of the split. Then the open
   string of the split: the order to which `J` switches on in `Z₁₂` at a product point (script: Taylor
   coefficients of `J(diag(Z₁, Z₂) + εC)` in `ε` at a product of a genus-3 and a genus-1 block, and at `E_i⁴`).
5. **The minimal class and the four curves** (Lean + statements). Lean: for commuting `x₁, …, x_g` with `x_i² = 0`
   in a commutative ring, `(∑ x_i)^m = m!·e_m(x)` (elementary symmetric polynomial). In `H^*(E^g) = Λ^*H¹` with
   `ω_i = a_i ∧ b_i` the class of `pr_i^*[pt]`, this gives `θ^g/g! = ω₁⋯ω_g` and **`θ^{g−1}/(g−1)! = ∑_i ∏_{j≠i} ω_j`,
   the sum of the `g` axis curves**: on a product of elliptic curves the minimal class is effective, the
   "product" case of Matsusaka–Ran. For `g = 2` on `E_i × E_i`: `θ = [E×0] + [0×E]`, two of the four curves; `Δ` and
   `Γ_i` are the cross terms. Link to S43's `integralHodgeConjectureFor_EiEi` (the minimal class lies in the span of
   the four curves, integrally). Statements, graded: Poincaré's formula (the Abel–Jacobi curve has the minimal
   class); Matsusaka–Ran (effective iff a Jacobian or a product of Jacobians); Igusa (in `A₄`, `J = 0` exactly on
   that closure); so in degree 4, **`J(Z) = 0` iff the minimal class of `A_Z` is effective** (a reading assembled
   from three sources, `[source]` each, `[hand]` for the assembly; check the closure and the products carefully);
   and the integral Hodge conjecture for one-cycles (is the minimal class algebraic when it is not effective?) with
   its known cases. "Up to 3 / at 4" again: every ppav of dimension `≤ 3` is a Jacobian or a product
   `[source]`, so the minimal class is effective there, matching `ΦJ⁽⁴⁾ = J⁽³⁾ = 0`.
6. **What a pinch does to the four curves** (script, exact linear algebra; statements). Limiting mixed Hodge
   structures on `H²(E × E′)` for three degenerations: (a) one factor pinched, `diag(τ, it)` (Φ); (b) both pinched
   together, `diag(it, it)`; (c) the coupled family `(it z; z it)`. Compute the monodromy (Picard–Lefschetz
   transvections), the weight filtration of `N = log T`, and which of `[E×0]`, `[0×E]`, `[Δ]`, `[Γ]` are invariant
   and of weight 2. Expected `[hand]`: in (a) the block classes survive and the cross terms do not (they land in
   weights 1 and 3, since `Hom(A, 𝔾_m) = 0`); in (b) `Δ` survives (`Hom(𝔾_m, 𝔾_m) = ℤ`). State the theorem of the
   fixed part and Cattani–Deligne–Kaplan as the general setting `[source]`. Relate to the split: Φ erases exactly
   the cross terms that theta does not see.
7. **Weil classes and the boundary** (statements + script; an investigation, may end open). The Weil-type locus of
   S43/S44 (`K = ℚ(i)`, signature `(2, 2)`, `det H = 1`) in `A₄`: which boundary strata of `A₄^*` its closure meets
   (a `K`-stable pinch lowers the dimension by 2, so the relevant operator is `Φ²`), and whether a Weil class
   specialises to a Weil class on an abelian surface of signature `(1, 1)`, where Weil classes are divisor classes
   (the four-curve situation). Script: exact monodromy on `Λ⁴_K H¹` for a `K`-stable degeneration of S43's family.
   Sources: van Geemen 1996 (theta functions and cycles on abelian fourfolds with `K = ℚ(i)`), Schoen, Markman
   2025 (all abelian fourfolds; what degeneration it uses). Say plainly that the Hodge conjecture for abelian
   fourfolds is Markman's theorem and that this stage only places it on the boundary picture. If the statement
   about the boundary cannot be sourced or checked, record it as open and stop there.
8. **The categorical package** (statements; Lean if cheap). Lattices under `⊕` form a commutative monoid; each
   `Θ^{(g)}` is a monoid morphism into `(M_*^{(g)}, ·)`; Φ makes the `M_*^{(g)}` an inverse system and the `Θ^{(g)}` a
   cone (stage 2). The genus of birth, the exact sequence `0 → S_k^{(g)} → M_k^{(g)} →Φ M_k^{(g−1)}`, and Siegel–Weil
   (`E_8^{(g)}` as the mass-weighted average of `Θ_{E₈⊕E₈}` and `Θ_{D₁₆⁺}`, `[source]`; with `ΦE = E` it gives the
   Eisenstein part, `J` the cuspidal part). Include the fork's proposed categorical entries only where the owner
   agrees (ask in the final message; do not write them unasked).
9. **The package** (synthesis, dictionary, outlines). Write `docs/S46-PACKAGE.md`, a self-contained account of
   S43–S46 (pointers to S41, S42) organised around the boundary of `A_g`: the two boundary operations (split, pinch);
   their Fourier duality; genus 1 (S45: `Φ` on degree one is the value at the cusp, `Δ` has a simple zero at the
   node, Kronecker's constant is `−π log det′Δ`); theta as a cone; `J` as the first cusp form of the tower; the
   minimal class and Matsusaka–Ran; the four curves as the base case; Weil classes at the boundary; what is proved,
   by whom, at which grade, and what is open. Every claim graded; theorem and date first; no novelty claims.
   Dictionary (`docs/DICTIONARY.md` §8): Satake compactification, cusp form, Klingen Eisenstein series, minimal
   class, Matsusaka–Ran criterion, limiting mixed Hodge structure, Hodge locus, inverse limit and cone. Outlines in
   `docs/PROOF-OUTLINES.md`. ROADMAP row S46 done.

Lean goes in `tau-track/TauTrack/Siegel/` for general Φ (stages 1–2, as library material next to the degree-two
files) and in `tau-track/TauTrack/S46/` for the rest. Not for Palomar on its own; general Φ may be, after review
(see `submissions/palomar/siegel.md`).

## Motif line
"Up to 3 / at 4": `J` lies in `ker Φ` from degree 4 on, and degree 4 is where the minimal class stops being
automatically effective. "Boundary" row of S44's table: the pinch (Φ) and the split, seen as one map. Each stage says
in one line how it relates to the four curves (`[E×0] + [0×E]` the minimal class, `Δ` and `Γ_i` the cross terms).

## Rules for every iteration
- **One idea per stage, stated before it is used.** Each stage's entry opens with the definitions it needs, in
  full, then the result, then one worked example with numbers, then (where there is one) a physical reading
  marked as an analogy. Modern term with the old one in brackets at first use. Teach with explicit examples:
  the owner has no formal course in Hodge theory, moduli spaces or Siegel modular forms.
- **Search first.** Before any Lean, `ls` and grep Mathlib, TauCeti and `tau-track/TauTrack/Siegel/`; reuse what
  exists; record the search. General definitions first, instances in their own files.
- **Verification.** `lake build` passes in tau-track; no `sorry` unless listed under open problems; every numeric
  claim lives in an asserting script (standard library) that has been run and exits 0; add each script to
  `docs/NUMERICS.md`. Floating-point claims state their precision and margin. Record failures; never hide them.
- **Grading.** Every claim tagged `[Lean]`, `[script]`, `[source, P]`, `[source, S]`, `[memory]` or `[hand]`. The
  `[memory]` attributions in this file are checked in stage 0 and regraded. No claim of novelty and no claim of
  progress on the Hodge conjecture or the Schottky problem; where a stage reaches an open case, say that it is open
  and stop there. Never present the unrefereed OpenAI CM-abelian claim as proved.
- **The motif and the four curves.** Each stage says in one line where it sits ("up to 3 / at 4", the boundary row)
  and how it relates to the four-curve key fact and to the split.
- **Hard lemmas.** If a lemma resists two iterations, write `docs/hard-lemmas/<name>.md` (self-contained) and list
  it in `S46-PROGRESS.md` as "parked for /math-proof:solo"; move on. If `math-proof/<name>/proof.md` exists, read it.
- **Outlines.** Add an outline to `docs/PROOF-OUTLINES.md` for each theorem proved.
- **Git.** Commit to formal-workshop only; `git add` only files you changed; end each commit message with the
  Co-Authored-By line the session specifies. Never push from the ~/Math root; never touch l-functions-and-physics,
  private/, Richard/, morley-smith-formal. Do not push without the owner's word. `docs/RALPH-S41.md` has an
  uncommitted edit of the owner's: leave it. The `leanprover-community/riemann-hypothesis` repository has no licence:
  read statements, copy no code.

## Done
When stages 0–6 are verified, stage 7 is done or recorded as open, and stages 8–9 are done, update row S46 in
`docs/ROADMAP.md` (summary and a pointer to `docs/S46-PROGRESS.md` and `docs/S46-PACKAGE.md`; replace "proposed"),
commit, and begin your final message with exactly:
<promise>S46 PACKAGE COMPLETE</promise>
If the stop hook does not pick the promise up after one retry, say so and stop; the owner will run
`/ralph-loop:cancel-ralph`.
