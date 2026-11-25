# Ralph loop: S44, after three: the Schottky form, Weil-type Jacobians, and where a formula stops

You are in ~/Math/formal-workshop (private). Keep the shell there. Each iteration: read the state, do
ONE stage (or one sub-stage), verify it, commit, update the state, stop.

## Motif and goal
"So something genuinely new begins after 3, and we already have its formula." (the owner's motif, 25 Nov 2026)

Follow the motif through four appearances on objects we already have, and find exactly where the formula works
and where it stops. This is exploration: no stage aims at a new result, and none claims one.
- **Theta series**: `E₈ ⊕ E₈` and `D₁₆⁺` agree in degrees 1–3 and differ in degree 4 by the Schottky form
  `J = Θ⁽⁴⁾_{E₈⊕E₈} − Θ⁽⁴⁾_{D₁₆⁺}` (S42 5(c)).
- **Curves**: Jacobians fill `ℍ_g` for `g ≤ 3` (`(g − 2)(g − 3)/2 = 0`), form the hypersurface `J = 0` at `g = 4`, and at
  `g = 5` the same formula no longer vanishes on all Jacobians.
- **Hodge**: the conjecture is a theorem in dimension `≤ 3`; Weil classes on abelian fourfolds are the first Hodge
  classes no product of divisors explains (S43 stage 6).
- **Where they meet**: hyperelliptic genus-4 curves `y² = x·h(x²)` have Jacobians of Weil type with `ℚ(i)` of
  signature `(2, 2)`, a 3-dimensional family inside the 4-dimensional Weil family, on which `J` vanishes.

Read first, every iteration: `docs/S44-PROGRESS.md` (create it in stage 0). Read once: `docs/S44-NOTES.md`,
`docs/S43-PROGRESS.md` (key fact; stages 5, 6, 8 and the addendum), `docs/S42-PROGRESS.md` (stage 5(c)),
`docs/DICTIONARY.md` (genus), ROADMAP rows S42, S43.

## Known input (25 Nov 2026)
- `[Lean]` `Siegel/Theta.lean`: `siegelTheta` in every degree; `siegelTheta_orthSum` (`Θ_{L⊕M} = Θ_L Θ_M`);
  `siegelTheta_fromBlocks` (`Θ⁽ⁿ⁺ᵐ⁾(diag(Z₁, Z₂)) = Θ⁽ⁿ⁾(Z₁)Θ⁽ᵐ⁾(Z₂)`); `ThetaModular.lean`: `thetaModularForm`,
  `thetaE8 n`; `Equivariance.lean`: `g_γ J_{γZ} = J_Z g_γ`; S43 `siegelPointN`, `WeilClasses.lean`.
- `[script]` S42 5(c) `e8e8_d16.py`: degrees 1–3 agree on roots; degree-4 differences on the six rank-4 root
  configurations in the ratios `40 : −12 : 6 : 2 : −1 : 1` (unit `5160960 = 2¹⁰·7!`).
- `[script]` S43 stage 6 `weil_classes.py`: `SU(H)`-invariants 1, 3, 1, `U(H)`-invariants 1, 1, 1; S43 addendum
  `four_curves_hermitian.py`: `NS(E_i × E_i)` = hermitian matrices over `ℤ[i]`.
- `[source, S]` Igusa (1981): `J` cuts out the Jacobian locus in genus 4 (through arXiv:0811.2259, S42 5(c)).
- `[source, S via search summary, to read]` Grushevsky–Salvati Manni arXiv:0809.1391: the genus-5 analogue does not
  vanish on all Jacobians; its zero set among curves is the trigonal divisor. A Torelli criterion (quoted in
  arXiv:1108.5393): a Jacobian with an automorphism of order 4 comes from a double cover or from a hyperelliptic
  curve with an order-4 automorphism squaring to the hyperelliptic involution.

## Stages (in order; split a stage if it is too big)
0. **Prior art, library scan, sources.** Create `docs/S44-PROGRESS.md` (stage table, components, open problems,
   searches, sources). Read and grade every anchor in S44-NOTES §3: Igusa 1981 and Poor–Yuen (through what is
   readable), Grushevsky–Salvati Manni 0809.1391 (what exactly vanishes where in genus 5), the Torelli criterion,
   van Geemen on Weil type, arXiv:1209.5997, Mumford 1969, the heterotic references. Search for a curve-theoretic
   construction of Weil classes on the Jacobians of `y² = x·h(x²)`. Scan Mathlib and TauCeti (`ls` first, no
   truncated greps) for theta functions with characteristics (`jacobiTheta₂` and relatives), Riemann theta in
   genus `g`, even unimodular lattices other than `E₈`, `D₁₆`, dimension formulas for level-one modular forms,
   Jacobians, the Torelli map; and `formal-conjectures` for the Schottky problem.
1. **The count** (Lean). `dim_ℂ ℍ_g = g(g + 1)/2` (the finrank of symmetric `g × g` matrices; search Mathlib first),
   Riemann's `3g − 3` (as a definition with a source), and the defect `(g − 2)(g − 3)/2`: zero exactly at `g = 2, 3`,
   positive from `4`. Teach the count with `g = 1, …, 5`.
2. **The formula, evaluated** (script, standard library, `cmath`). Theta constants with characteristics in genus
   `g ≤ 5`; the even ones (`2^{g−1}(2^g + 1)`); `Θ_{E₈}` and `Θ_{D₁₆⁺}` through them, checked against S42 5(c) in
   degree 1 (coefficients) and against direct lattice sums in degree 2 at a few `Z`; then `J⁽ᵍ⁾` at random points:
   zero to working precision for `g = 1, 2, 3`, non-zero for `g = 4`; zero at block-diagonal `Z` in genus 4. Record
   the precision honestly.
3. **The product principle** (Lean). From `siegelTheta_fromBlocks`: if lattices `A, B` have equal theta series
   in degrees `n` and `m`, their degree-`(n + m)` series agree on `diag(Z₁, Z₂)`. Corollary, with the degree `≤ 3`
   equalities for `E₈ ⊕ E₈` and `D₁₆⁺` as named hypotheses (sourced): `J⁽⁴⁾` vanishes on all products in genus 4,
   in particular at `i·1₄` (`E_i⁴`, the four curves on pairs of factors). `D₁₆⁺` as a Lean lattice is optional;
   the general lemma does not need it.
4. **A genus-4 Jacobian, numerically** (script). The normalised period matrix of one hyperelliptic genus-4 curve
   (from the differentials `xᵏ dx/y` and a homology basis, numerical integration with the endpoint singularities
   removed by substitution); check `Z = Zᵀ`, `Im Z > 0`, and `J(Z) ≈ 0`; perturb `Z` off the locus and see
   `J ≠ 0`. If the period computation resists two iterations, park it as a hard lemma and use stage 2's product
   points instead.
5. **Weil-type Jacobians** (script; Lean for the signature if reachable). For `y² = x·h(x²)`: `σ*` on `xᵏ dx/y` has
   eigenvalues `i, −i, i, −i` (signature `(2, 2)`), `σ²` is the hyperelliptic involution; the family has
   dimension 3 against the Weil family's 4 and the Jacobian hypersurface's 9 in 10. With stage 4's period matrix
   for one member, verify that `σ*` is an integral symplectic `M` with `M² = −1` commuting with `J_Z`: the Jacobian is
   a point of the Weil family, and `J = 0` there. At S43 stage 6's Cayley points of `U(H)`, evaluate `J`: non-zero
   values mark Weil-type abelian fourfolds that are not Jacobians.
6. **What the curve gives** (script + statement). The classes built from `(J(C), θ, ℤ[i])` (Abel–Jacobi images of
   symmetric powers, images of `C` under `ℤ[i]`-endomorphisms, Pontryagin products) are `U(H)`-invariant: compute
   them in `Λ⁴` and check that they lie in `ℚθ²`. Say plainly that the Weil classes need a construction that breaks
   `U(H)`, and record what stage 0 found about constructions on this family. No claim beyond the sources.
7. **After four** (statements + script if cheap). Genus 5: what Grushevsky–Salvati Manni prove (the formula's
   zero set among curves), with the dimension count (`12` in `15`); the general Schottky problem (Shiota,
   Krichever) as statements. The Hodge side after 4: Mumford's fourfolds (extra Hodge classes with `End = ℤ`),
   Markman's sixfolds. A scorecard table: phenomenon, up to 3, at 4, the formula, after 4.
8. **Physical reading and synthesis.** The heterotic strings (`E₈ × E₈`, `Spin(32)/ℤ₂`): same lattice partition
   function through genus 3, different at genus 4 only off the Jacobian locus, and the genus-5 cosmological
   constant; all graded, the physics marked as an analogy except where a source states the link. Then the
   synthesis in the progress file, with the four-curve key fact of S43 placed in the table (products are the
   boundary of the Jacobian locus).
9. **Dictionary.** Add to `docs/DICTIONARY.md`: Jacobian, period matrix (Riemann), Torelli theorem, Schottky
   problem, Schottky form, theta constant with characteristic, hyperelliptic curve, trigonal curve, even
   unimodular lattice, Mumford's fourfolds (exceptional Hodge groups).
Do not go beyond stage 9.

## Rules for every iteration
- **One idea per stage, stated before it is used.** Each stage's entry opens with the definitions it needs, in
  full, then the result, then one worked example with numbers, then (where there is one) a physical reading
  marked as an analogy. Modern term with the old one in brackets at first use. Teach with explicit examples:
  the owner has no formal course in Riemann surfaces, cohomology or representation theory.
- **Search first.** Before any Lean, `ls` and grep Mathlib and TauCeti; reuse what exists; record the search. Lean
  that needs TauCeti goes in `tau-track/TauTrack/S44/`; general definitions first, instances in their own files.
- **Verification.** `lake build` passes in tau-track; no `sorry` unless listed under open problems; every numeric
  claim lives in an asserting script that has been run and exits 0; add each script to `docs/NUMERICS.md`.
  Floating-point claims state their precision and margin. Record failures; never hide them.
- **Grading.** Every claim tagged `[Lean]`, `[script]`, `[source, P]`, `[source, S]`, `[memory]` or `[hand]`. No claim of
  novelty or of progress on the Schottky problem or the Hodge conjecture; where a stage reaches an open case, say
  that it is open and stop there.
- **The motif.** Each stage says in one line where its result sits in the motif table (up to 3, at 4, the formula,
  after 4), and how it relates to the four-curve key fact.
- **Hard lemmas.** If a lemma resists two iterations, write `docs/hard-lemmas/<name>.md` (self-contained) and list
  it in `S44-PROGRESS.md` as "parked for /math-proof:solo"; move on. If `math-proof/<name>/proof.md` exists, read it.
- **Outlines.** Add an outline to `docs/PROOF-OUTLINES.md` for each theorem proved.
- **Git.** Commit to formal-workshop only; `git add` only files you changed; end each commit message with the
  Co-Authored-By line the session specifies. Never push from the ~/Math root; never touch l-functions-and-physics,
  private/, Richard/. Do not push without the owner's word. `docs/RALPH-S41.md` has an uncommitted edit of the
  owner's: leave it.

## Done
When stages 0–7 are verified and stages 8–9 are done or parked as hard lemmas, add row S44 to `docs/ROADMAP.md`
(summary and a pointer to the progress file; replace the "proposed" row), commit, and begin your final message
with exactly:
<promise>S44 AFTER THREE COMPLETE</promise>
If the stop hook does not pick the promise up after one retry, say so and stop; the owner will run
`/ralph-loop:cancel-ralph`.
