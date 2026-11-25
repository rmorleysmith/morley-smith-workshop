# Ralph loop: S45 (S44 addendum), the systole of a torus as a Morse function on M₁

You are in ~/Math/formal-workshop (private). Keep the shell there. Each iteration: read the state, do
ONE stage (or one sub-stage), verify it, commit, update the state, stop.

Read first, every iteration: `docs/S45-PROGRESS.md` (create it in stage 0). Read once: `docs/S44-PROGRESS.md`
(stages 3 and 8, the synthesis, the S43 key fact "Four curves give everything"), `docs/DICTIONARY.md` (genus,
Jacobian, Schottky form), ROADMAP rows S44 and S45, and `ModularSystole` in morley-smith-formal (read only).

Status: **on the roadmap as S45** (owner's decision, 25 Nov 2026), launched 25 Nov 2026. S44 itself is complete;
this is a short follow-on with the rules at the end of this file (those of `docs/RALPH-S44.md`). The owner's question,
25 Nov 2026: can a Hessian find the singularities of moduli space and the squeeze points between genera? And,
later the same day: "the Hessian can be used to show singularities as nodal curves, and orbifold points". This
addendum does the genus-1 case.

**Three meanings of "singular" here, kept apart.** (a) A *nodal curve* is a singular curve (locally `xy = 0`), but
it is a smooth point of the compactified moduli space: it sits on the boundary. (b) An *orbifold point* is a curve
with extra automorphisms (i: the square torus, order 4; ρ: the hexagonal torus, order 6). In genus 1 the coarse
space is the j-line, which is smooth there; the orbifold points are singular only for the orbifold structure.
(c) A *critical point* of the systole. The Hessian meets (a) through the Morse lemma: a non-degenerate critical
point of a holomorphic `f(x, y)` looks like `f = xy`, so the level curve through it is nodal, and the loop that
pinches is the vanishing cycle (Picard–Lefschetz) [memory]. It meets (b) through convexity (stage 6). At (c) the
systole has no Hessian (ties of shortest vectors), and the tie count replaces it (stage 3).

## Idea in one paragraph
Two different "systoles" occur in the corpus. **The systole of the modular surface** is a single number, the
length of its shortest closed geodesic: `4 log φ` (`ModularSystole`, morley-smith-formal; the Γ(N) version is
TauCeti's `CongruenceSubgroups/Systole.lean`). **The systole as a function on moduli space** assigns to each flat
torus `ℂ/(ℤ + τℤ)`, scaled to area 1, the squared length of its shortest closed geodesic:
`sys(τ) = min_{(m,n) ≠ 0} |m + nτ|² / Im τ`. It is SL(2, ℤ)-invariant, so it is a function on M₁ = ℍ/SL(2, ℤ).
It is not smooth (a minimum of smooth functions), but it is a *topological Morse function* [memory: Akrout], and
its critical points are exactly the two orbifold points: the maximum at ρ (hexagonal lattice, value
`2/√3 = γ₂`, Hermite's constant) and a saddle at i (square lattice, value 1). Towards the cusp it decreases to 0:
that is the pinching ("squeeze") direction, where the torus degenerates to a nodal curve. This is the genus-1 case
of Akrout's theorem and of Voronoi's theory of perfect and eutactic forms (Bavard and Schmutz Schaller for
surfaces) [memory, check in stage 0].

## Library (found 25 Nov 2026, to be re-scanned in stage 0)
- Mathlib: `ModularGroup.fd`, `exists_smul_mem_fd`, `ρ_mem_fd`, `I_mem_fd`, `three_le_four_mul_im_sq_of_mem_fd`
  (`3 ≤ 4 (Im τ)²` on `fd`: stage 2's inequality), `eq_smul_self_of_mem_fdo_mem_fdo`
  (`Mathlib/NumberTheory/Modular.lean`; all checked present 25 Nov 2026).
- TauCeti: `Algebra/Module/ZLattice/Hexagonal.lean` (hexagonal lattice, covolume `√3/2`, dual minimum `4/3`);
  `LinearAlgebra/IntegralLattice/PosDef/Minkowski.lean` (minimum vs determinant, the general Hermite-type bound);
  `NumberTheory/ModularForms/CongruenceSubgroups/Systole.lean`.

## Stages
0. **Sources and scan.** Grade: Akrout (systole is topologically Morse), Bavard (Voronoi theory for the systole),
   Schmutz Schaller (critical points, genus 2), Jenni (the Bolza surface maximises the genus-2 systole), Hermite and
   Lagrange/Gauss for `γ₂ = 2/√3`, Deligne–Mumford for the nodal boundary. `ls` Mathlib and TauCeti for Hermite's
   constant, reduced binary quadratic forms, and the minimum of a lattice. Create `docs/S45-PROGRESS.md` (stage
   table, components, open problems, searches, sources) and record everything there; add a one-line pointer to it
   at the end of `docs/S44-PROGRESS.md`.
1. **The formula on the fundamental domain** (Lean). For `τ` in `fd`: `|m + nτ|² ≥ 1` for `(m, n) ≠ 0`
   (from `m² + 2mn Re τ + n²|τ|² ≥ m² − |mn| + n² ≥ 1`), so `sys(τ) = 1/Im τ`. With `exists_smul_mem_fd` and
   invariance, `sys` is well defined on M₁. Worked example: `τ = 2i`, shortest vector 1, `sys = 1/2`.
2. **The maximum** (Lean). `sys τ ≤ 2/√3` on ℍ, with equality exactly on the orbit of ρ. Link to TauCeti's
   hexagonal lattice (scaled: minimum 1, covolume `√3/2`). This is `γ₂ = 2/√3`.
3. **The saddle** (Lean). `sys(i) = 1`; along the arc `τ = e^{iθ}`, `π/3 ≤ θ ≤ 2π/3`, `sys = 1/sin θ ≥ 1` (minimum at
   i); along `τ = it`, `t ≥ 1`, `sys = 1/t ≤ 1` (maximum at i). So every neighbourhood of i holds larger and
   smaller values: i is neither a local maximum nor a local minimum. The ties: shortest vectors `±1` in the
   interior of `fd`, `±1, ±τ` on the arc, and six at ρ. The index is the rank of the gradients of the tying
   lengths (Akrout) [memory]: at i the gradients of `1/y` and `|τ|²/y` are `(0, −1)` and `(0, 1)`, antiparallel, rank 1
   (a saddle); at ρ three gradients span the plane, rank 2 (a maximum). Voronoi's theorem (perfect and eutactic
   implies a local maximum of Hermite's invariant) is the reason ρ is a maximum.
4. **No other critical points** (Lean if reachable, else script + statement). At every other point of `fd`
   (identifications on the boundary included) there is a path along which `sys` strictly increases and one along
   which it strictly decreases. Script: evaluate `sys` on a grid in `fd` and assert the shape (asserting,
   standard library); add it to `docs/NUMERICS.md`.
5. **The squeeze** (statement + script). As `Im τ → ∞` (the cusp), `sys → 0`: the shortest geodesic is pinched and
   the torus tends to a nodal curve, the boundary point of M̄₁. Relate to S44: in genus g the separating pinch
   gives product Jacobians (where the Schottky form vanishes, S44 stage 3) and the non-separating pinch runs to the
   cusp of A_g (the Φ operator).
6. **Genus 2 and beyond** (statements only). Jenni's Bolza maximum, Schmutz Schaller's critical points, Akrout's
   theorem, and the smooth Hessian that finds orbifold points: Kerckhoff's proof of Nielsen realisation
   (convexity of length functions along earthquake paths, 1983) and Wolpert's Weil–Petersson convexity (1987, a
   second proof). A sum of length functions over the orbit of a finite group is proper and strictly convex, so
   its unique minimum is fixed by the group: a curve with that group of automorphisms, an orbifold point [memory].
   All graded; no claims beyond the sources.
7. **Dictionary and outlines.** `docs/DICTIONARY.md`: systole, topological Morse function, Hermite constant,
   perfect and eutactic form, nodal curve, Deligne–Mumford compactification. Outlines in `docs/PROOF-OUTLINES.md`.
8. **The Epstein zeta function as the smooth systole** (added 25 Nov 2026 after stages 0–7, by the owner's
   choice; the idea came from a fork session, endorsed by the owner as "extremely useful" for the exposition of
   ζ and L-functions; `private/ideas/IDEAS-LOG.md`, 25 Nov 2026). Split into sub-stages:
   - 8(a) **Sources and library.** Grade: the real-analytic Eisenstein series and its Fourier expansion; Rankin
     1953, Cassels 1959, Ennola 1964, Diananda 1964 (the Epstein zeta function is minimal at the hexagonal lattice
     for every `s > 0`); Montgomery 1988 (the same for theta functions); Kronecker's first limit formula. Reuse
     TauCeti's `Analysis/Complex/UpperHalfPlane/Laplacian.lean` (`Δ = −y²(∂ₓ² + ∂ᵧ²)`, `Δ y^s = s(1 − s)y^s`,
     isometry invariance) and `NumberTheory/LFunctions/Theta/Epstein.lean` (Mellin of `θ_L − 1`), and the
     corpus's S41/S42 Epstein functional equation and S27 Eisenstein series.
   - 8(b) **Lean.** `Z(τ, s) = Σ′ ℓ_{m,n}(τ)^{−s}` (area-1 normalisation of the real-analytic Eisenstein series);
     each term satisfies `Δ(ℓ^{−s}) = s(1 − s)ℓ^{−s}` (TauCeti's convention; `s(s − 1)` for `y²(∂ₓ² + ∂ᵧ²)`), from
     TauCeti's power law and isometry invariance (each `ℓ^{−s}` is a constant times `(Im γτ)^s`). If reachable:
     `ΔZ = s(1 − s)Z` for `Re s > 1` (differentiation under the sum).
   - 8(c) **Script.** `Z^{−1/s} → sys` as `s → ∞` (the soft minimum; Chen's `sys_T` with `T = 1/s` on
     log-lengths); `ΔZ = s(s − 1)Z` by finite differences; `∇Z = 0` at i and ρ, and a scalar Hessian at ρ (forced by
     the order-3 rotation); `Z` minimal at ρ for several `s`; Kronecker's limit formula numerically, in the
     τ-differences `Z(τ₁, s) − Z(τ₂, s) → −(π/6) log(y₁⁶|Δ(τ₁)|/(y₂⁶|Δ(τ₂)|))` as `s → 1`, so that `y⁶|Δ|` has its
     maximum at ρ, a saddle at i, and `→ 0` at the node `q = 0` (stage 5(a)).
   - 8(d) **Synthesis.** One function with a Hessian at both orbifold points and the node in its constant term;
     the owner's Mellin/Möbius question (the functional equation as the Fourier dual of `S`, Riemann's split at
     `t = 1` as a split at the square torus i); the correction that Epstein zeta functions of a direct sum do
     not factor (theta does; Garrett's pullback formula for Siegel Eisenstein series). Dictionary: Epstein zeta
     function, real-analytic Eisenstein series, Kronecker limit formula.

Lean goes in `tau-track/TauTrack/S44/Systole/`. Not for Palomar on its own (notability floor, see
`submissions/palomar/siegel.md`, 21 Nov afternoon); it belongs with the notes on orbifold points.

## Motif line
Up to 3 / at 4 does not apply in genus 1; the stage's place in the S44 table is the "boundary" row: the
pinching that produces products and the cusp, seen in its simplest case.

## Rules for every iteration
- **One idea per stage, stated before it is used.** Each stage's entry opens with the definitions it needs, in
  full, then the result, then one worked example with numbers, then (where there is one) a physical reading
  marked as an analogy. Modern term with the old one in brackets at first use. Teach with explicit examples:
  the owner has no formal course in Riemann surfaces, Morse theory or moduli spaces.
- **Search first.** Before any Lean, `ls` and grep Mathlib and TauCeti; reuse what exists; record the search. Lean
  goes in `tau-track/TauTrack/S44/Systole/`; general definitions first, instances in their own files.
- **Verification.** `lake build` passes in tau-track; no `sorry` unless listed under open problems; every numeric
  claim lives in an asserting script (standard library) that has been run and exits 0; add each script to
  `docs/NUMERICS.md`. Floating-point claims state their precision and margin. Record failures; never hide them.
- **Grading.** Every claim tagged `[Lean]`, `[script]`, `[source, P]`, `[source, S]`, `[memory]` or `[hand]`. The
  `[memory]` attributions in this file (Akrout, Bavard, Schmutz Schaller, Jenni, Kerckhoff, Wolpert,
  Picard–Lefschetz) are checked in stage 0 and regraded. No claim of novelty; where a stage reaches an open case,
  say that it is open and stop there.
- **The motif.** Each stage says in one line where it sits in S44's table (the "boundary" row) and how it relates
  to the four-curve key fact (products of elliptic curves are where the separating pinch lands).
- **Hard lemmas.** If a lemma resists two iterations, write `docs/hard-lemmas/<name>.md` (self-contained) and list
  it in `S45-PROGRESS.md` as "parked for /math-proof:solo"; move on. If `math-proof/<name>/proof.md` exists, read it.
- **Outlines.** Add an outline to `docs/PROOF-OUTLINES.md` for each theorem proved.
- **Git.** Commit to formal-workshop only; `git add` only files you changed; end each commit message with the
  Co-Authored-By line the session specifies. Never push from the ~/Math root; never touch l-functions-and-physics,
  private/, Richard/, morley-smith-formal. Do not push without the owner's word. `docs/RALPH-S41.md` has an
  uncommitted edit of the owner's: leave it.

## Done
When stages 0–5 are verified and stages 6–7 are done or parked as hard lemmas, update row S45 in
`docs/ROADMAP.md` (summary and a pointer to `docs/S45-PROGRESS.md`; replace "proposed"), commit, and begin your
final message with exactly:
<promise>S45 SYSTOLE COMPLETE</promise>
If the stop hook does not pick the promise up after one retry, say so and stop; the owner will run
`/ralph-loop:cancel-ralph`.

Stages 0–7 were completed on 25 Nov 2026 (promise given). **Stage 8** (added afterwards): when 8(a)–8(d) are done
or parked as hard lemmas, update row S45 in `docs/ROADMAP.md`, commit, and, if it runs as a loop, begin the final
message with exactly:
<promise>S45 STAGE 8 COMPLETE</promise>
