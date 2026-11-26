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
conjecture, can we weave in the siegel phi operator here?"). Launched 26 Nov 2026: "Start the loop, proceed
ambitiously". So attempt the Lean wherever it is reachable rather than stopping at statements (the general Φ, the
cusp-form theorem for `J`, the reflection lines, the minimal class), and still park a lemma that resists two
iterations.

## Idea in one paragraph
A principally polarised abelian variety of dimension `g` is a point `Z` of the Siegel upper half-space `ℍ_g`
(its period matrix, up to `Sp(2g, ℤ)`). There are two ways to reach the boundary. **Splitting** sets the coupling
`Z₁₂` to 0: `Z = diag(Z₁, Z₂)` is a product `A₁ × A₂`, an interior point of `A_g` where theta series factor
(`Θ_{L}(diag(Z₁, Z₂)) = Θ_L(Z₁)Θ_L(Z₂)`, the owner's split). **Pinching** sends one diagonal entry to `i∞`:
`diag(Z′, it)`, `t → ∞`, degenerates the last elliptic factor to a nodal curve, and Siegel's operator
`(ΦF)(Z′) = lim_{t→∞} F(diag(Z′, it))` reads off a form of degree `g − 1`: restriction to the boundary stratum
`A_{g−1}` of the Satake compactification `[source, P]`. In Fourier coefficients the two operations are dual: the split
sums out the off-diagonal index `M₁₂` (it pairs with `Z₁₂`), Φ keeps only the indices `M′ ⊕ 0` (`[hand]`). The
kernel of Φ is the cusp forms. The Schottky form `J = Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}` is zero in degrees `≤ 3` and is born as a
cusp form in degree 4, where it vanishes exactly on the closure of the Jacobian locus (Igusa `[source, P]` through van
der Geer); it is the Ikeda lift of Ramanujan's `Δ` (van der Geer, Ex. 21.2, `[source, P]`), the cusp form whose simple
zero at the node S45 studied. By Matsusaka–Ran `[source, S]`, the Jacobian closure is where the **minimal curve class**
`θ^{g−1}/(g−1)!` is represented by an effective curve. So in degree 4, `J` detects effectivity of a Hodge class, and Φ
explains why nothing is detected before degree 4. And degree 4 is where more fails: on a very general ppav of
dimension `g ≥ 4` the minimal class is **not even algebraic** (Engel–de Gaay Fortman–Schreieder, arXiv:2507.15704,
unrefereed as far as checked, `[source, P]`), proved by degenerating to the boundary of `A_g` (Mumford
degenerations, monodromy, regular matroids); in dimensions 4 and 5 twice it is (every ppav is a Prym;
Beckmann–de Gaay Fortman). The boundary, where Φ lives, is where that obstruction is found. The four curves are the base case: on `E_i × E_i` the minimal class is `[E×0] + [0×E]`, the two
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
0. **Sources and scan.** A source check was made on 26 Nov 2026 before the loop: start from "Sources checked
   26 Nov 2026" in `docs/S46-PHI-NOTES.md` (citations, statements, grades, and five corrections), copy it into the
   progress file, and close its gaps: `ΦE_k^{(g)} = E_k^{(g−1)}` (stated nowhere that was read); Matsusaka 1959 and
   Ran 1981 themselves; the statement of Engel–de Gaay Fortman–Schreieder that fixes `g ≥ 4` and its matroid input
   (is `M(K₅)`, rank 4, the reason?); the boundary components of `U(n, n)` loci; the discriminant conventions of
   Markman, Koike and Brosnan against S43's `det H = 1` (S43's open item); Poincaré's formula. Re-scan Mathlib,
   TauCeti and the corpus (list above) for Φ, Satake, cusp forms, `restrictLeft`, Fourier coefficients, exterior
   powers of `H¹`, Hodge classes, matroids (`Mathlib/Combinatorics/Matroid/`). Create `docs/S46-PROGRESS.md` (stage
   table, components, open problems, searches, sources) and record everything there.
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
   from three sources, `[source]` each, `[hand]` for the assembly; check the closure and the products carefully).
   Then the ladder of conditions on the minimal class `γ_θ`, each with its source: effective (Jacobians and their
   products, `J = 0` in degree 4) ⊂ algebraic (the integral Hodge conjecture for one-cycles; equivalent to
   algebraicity of `γ_θ`, Beckmann–de Gaay Fortman Thm 1.1; true for products of Jacobians, Thm 1.2; for Pryms
   `2γ_θ` is algebraic) ⊂ Hodge (always). On a very general ppav of dimension `≥ 4`, `γ_θ` is not algebraic
   (Engel–de Gaay Fortman–Schreieder, unrefereed; say so each time). In dimension 4 every ppav is a Prym `[source]`,
   so there the minimal algebraic multiple of `γ_θ` is 1 on the Jacobian closure and 2 at a very general point
   (`[hand]` from the sources; check). "Up to 3 / at 4" again: every ppav of dimension `≤ 3` is a Jacobian or a
   product `[source]`, so `γ_θ` is effective there, matching `ΦJ⁽⁴⁾ = J⁽³⁾ = 0`; at 4, `J` switches on and `γ_θ`
   can stop being algebraic.
6. **The cusp.** Two sub-stages.

   6(a) **What a pinch does to the four curves** (script, exact linear algebra; statements). Limiting mixed Hodge
   structures on `H²(E × E′)` for three degenerations: (a) one factor pinched, `diag(τ, it)` (Φ); (b) both pinched
   together, `diag(it, it)`; (c) the coupled family `(it z; z it)`. Compute the monodromy (Picard–Lefschetz
   transvections), the weight filtration of `N = log T`, and which of `[E×0]`, `[0×E]`, `[Δ]`, `[Γ]` are invariant
   and of weight 2. Expected `[hand]`: in (a) the block classes survive and the cross terms do not (they land in
   weights 1 and 3, since `Hom(A, 𝔾_m) = 0`); in (b) `Δ` survives (`Hom(𝔾_m, 𝔾_m) = ℤ`). State the theorem of the
   fixed part and Cattani–Deligne–Kaplan as the general setting `[source]`. Relate to the split: Φ erases exactly
   the cross terms that theta does not see.

   6(b) **From the cusp: critical points at the boundary and the geodesics to the others** (the owner's approach,
   26 Nov 2026: "analysing the cusps should be sufficient … any critical point on the cusp, we can calculate the
   geodesics to other points"; Lean + script). Definitions first: gradient flow line, Morse–Smale complex,
   Witten's complex (Witten, *Supersymmetry and Morse theory*, 1982: critical points and the flow lines between them
   compute the cohomology; this is where supersymmetry enters, `[source]`).
   - **The reflection lines are flow lines of every invariant function** (`[hand]`, then Lean). The sides of the
     fundamental domain, `x = 0` (from i to the cusp), `x = −1/2` (from ρ to the cusp) and the arc `|τ| = 1` (from i to ρ),
     are the fixed sets of the reflections `τ ↦ −τ̄`, `τ ↦ −1 − τ̄`, `τ ↦ 1/τ̄`, which normalise `SL(2, ℤ)`. If `F` is
     invariant under a reflection `R`, the derivative of `F` at a fixed point of `R` vanishes on the `(−1)`-eigenvector
     of `dR`, so the gradient is tangent to the fixed line; the fixed lines are geodesics. Lean: generalise
     `fderiv_eq_zero_of_comp_eq` (`Systole/Epstein.lean`) to a real-linear derivative (`L ∘ dR = L` kills the image of
     `dR − 1`), prove `E*(−τ̄, s) = E*(τ, s)` and the two other reflections, and conclude that the normal derivative of
     `E*(·, s)` vanishes on the three lines. So the geodesics from the cusp to i and ρ, and from i to ρ, are gradient
     lines of the systole, of `E*` for every `s > 1`, and of `det′Δ` at once.
   - **The cusp as a critical point** (statements + script). On `M̄₁` the systole extends by 0 at the cusp
     (`sys = 2π/log(1/|q|)`, S45 `[Lean]`), its minimum; `det′Δ = (y⁶|Δ|)^{1/6} → 0` there; the coarse count
     (maximum ρ, minimum the cusp) is `χ(ℙ¹) = 2`, and i, a saddle upstairs, is regular on the coarse curve (S45 stage 4).
     Script: integrate the gradient flow of `det′Δ` and of `E*(·, 2)` from random starts; every flow line ends at ρ or
     the cusp; the separatrices are the three reflection lines; record the Morse–Smale complex.
   - **What the cusp determines** (statements, graded). Forms: everything (the q-expansion principle,
     `Siegel/FourierUnique.lean`, `[Lean]`). Hodge structures near the cusp: the nilpotent orbit of the limiting mixed
     Hodge structure, up to exponentially small error (Schmid 1973, `[source]`); in genus 1 the period map is its own
     nilpotent orbit. Cycles: not by themselves; the cusp can show an obstruction (stage 7(a)) but not algebraicity.
   - **Genus 2 and the split as a reflection locus** (`[hand]`, script; Lean if reachable). `Z ↦ DZD`,
     `D = diag(1, −1)`, is in `Sp(4, ℤ)` (as `(D, 0; 0, D)`) and fixes exactly the block-diagonal matrices: the product
     locus is the fixed set of `Z₁₂ ↦ −Z₁₂`, totally geodesic, so the gradient of every `Sp(4, ℤ)`-invariant function is
     tangent to it. The four-curve point `diag(i, i)` is fixed by more (the stabiliser of `E_i × E_i`), so it is a forced
     critical point of every invariant function in the sense of S45 stage 8. Higher genus: Chen's smoothed systole has
     its critical points on boundary strata by the product rule (S45 stage 0(b), `[source, S]`); place Φ's stratum
     among them.
7. **What the boundary proves** (statements + scripts; 7(b) is an investigation and may end open).
   - 7(a) **The obstruction at 4.** Engel–de Gaay Fortman–Schreieder find the failure of the integral Hodge
     conjecture by degenerating a very general ppav to the boundary of `A_g` (multivariable Mumford degenerations),
     reading the monodromy, and using regular matroids that are not cographic; degenerations of Jacobians give
     cographic matroids (the dual graph of the nodal curve) `[source, P]`, statements to be read exactly in stage 0.
     Script, exact: the graphic matroid of `K₅` is regular, of rank 4, and not cographic (`K₅` is not planar), while
     every regular matroid of rank `≤ 3` is cographic (graphs on `≤ 4` vertices are planar; `R₁₀` has rank 5)
     (`[hand]`; check against the paper before claiming it is their reason for `g ≥ 4`). If it holds, this is the
     motif in a third form: the first non-cographic regular matroid has rank 4. Relate to Φ: Φ is the Satake shadow
     of these degenerations (it forgets the toric data a matroid records); say plainly that the proof uses the
     toroidal boundary, not Φ. Four curves: pinching both components of the curve `E ∪ E` (two elliptic curves
     meeting in a point, the minimal-class curve of `E × E`, stage 5) gives a stable curve whose dual graph is two
     loops joined by a bridge; work out its matroid and check that it is cographic (`[hand]`, then script).
   - 7(b) **Weil classes.** The Weil-type locus of S43/S44 (`K = ℚ(i)`, signature `(2, 2)`, `det H = 1`) in `A₄`.
     Sources: Brosnan, arXiv:2609.14169 (with `disc = det ∈ ℚ^×/Nm K^×`: an isotropic `K`-subspace of dimension `n`
     exists iff `disc = (−1)^n`; Weil fourfold families always meet the boundary); a `K`-stable pinch lowers the
     dimension by 2 (an isotropic `K`-line is an isotropic `ℚ`-plane), so the boundary curves sit in `A₂` as
     `U(1, 1)` loci, where Weil classes are divisor classes (the four-curve situation) `[memory]` for the general
     parabolic picture. Script: exact monodromy on `Λ⁴_K H¹` for a `K`-stable degeneration of S43's family, and
     which Weil classes are invariant of weight 4. State plainly: the Hodge conjecture for abelian fourfolds is
     Markman's theorem (arXiv:2502.03415, Cor. 1.6.1; his degeneration stays inside the Weil locus of `A₆`, it does
     not go to the boundary), with van Geemen 1996 (theta functions, `K = ℚ(i)`) and Schoen 1988/1998 as earlier
     cases; this stage only places them on the boundary picture. If a boundary statement cannot be sourced or
     checked, record it as open and stop there.
8. **The categorical package** (statements; Lean if cheap). Lattices under `⊕` form a commutative monoid; each
   `Θ^{(g)}` is a monoid morphism into `(M_*^{(g)}, ·)`; Φ makes the `M_*^{(g)}` an inverse system and the `Θ^{(g)}` a
   cone (stage 2). The genus of birth, the exact sequence `0 → S_k^{(g)} → M_k^{(g)} →Φ M_k^{(g−1)}`, and Siegel–Weil
   (`E_8^{(g)}` as the mass-weighted average of `Θ_{E₈⊕E₈}` and `Θ_{D₁₆⁺}`, `[source]`; with `ΦE = E` it gives the
   Eisenstein part, `J` the cuspidal part). Include the fork's proposed categorical entries only where the owner
   agrees (ask in the final message; do not write them unasked).
9. **The package** (synthesis, dictionary, outlines). Write `docs/S46-PACKAGE.md`, a self-contained account of
   S43–S46 (pointers to S41, S42) organised around the boundary of `A_g`: the two boundary operations (split, pinch);
   their Fourier duality; genus 1 (S45: `Φ` on degree one is the value at the cusp, `Δ` has a simple zero at the
   node, Kronecker's constant is `−π log det′Δ`); theta as a cone; `J` as the first cusp form of the tower and the
   Ikeda lift of `Δ` (so S45's node and S44's Schottky form are one lift apart); the minimal class, Matsusaka–Ran
   and the ladder effective ⊂ algebraic ⊂ Hodge; the obstruction at 4 found at the boundary; the four curves as the
   base case; Weil classes at the boundary; what is proved, by whom, at which grade, and what is open. Every claim
   graded; theorem and date first; no novelty claims. Dictionary (`docs/DICTIONARY.md` §8): Satake compactification,
   cusp form, Klingen Eisenstein series, Ikeda lift, minimal class, Matsusaka–Ran criterion, integral Hodge
   conjecture, regular and cographic matroid, limiting mixed Hodge structure, Hodge locus, inverse limit and cone.
   Outlines in `docs/PROOF-OUTLINES.md`. ROADMAP row S46 done.

Lean goes in `tau-track/TauTrack/Siegel/` for general Φ (stages 1–2, as library material next to the degree-two
files) and in `tau-track/TauTrack/S46/` for the rest. Not for Palomar on its own; general Φ may be, after review
(see `submissions/palomar/siegel.md`).

## Motif line
"Up to 3 / at 4", in three forms: `J` is born in `ker Φ` in degree 4; degree 4 is where the minimal class stops
being automatically effective, and on a very general ppav stops being algebraic (unrefereed); and, to check in 7(a),
rank 4 is where the first non-cographic regular matroid appears. "Boundary" row of S44's table: the pinch (Φ) and
the split, seen as one map. Each stage says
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
  and stop there. Never present an unrefereed claim as proved: the OpenAI CM-abelian claim, and
  Engel–de Gaay Fortman–Schreieder (arXiv:2507.15704) until it is published; cite each as "claimed".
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
When stages 0–6 (6(a) and 6(b)) are verified, stage 7 is done or recorded as open, and stages 8–9 are done, update row S46 in
`docs/ROADMAP.md` (summary and a pointer to `docs/S46-PROGRESS.md` and `docs/S46-PACKAGE.md`; replace "proposed"),
commit, and begin your final message with exactly:
<promise>S46 PACKAGE COMPLETE</promise>
If the stop hook does not pick the promise up after one retry, say so and stop; the owner will run
`/ralph-loop:cancel-ralph`.
