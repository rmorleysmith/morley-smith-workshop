# S44 addendum (draft, 25 Nov 2026): the systole of a torus as a Morse function on M₁

Status: **on the roadmap as S45** (owner's decision, 25 Nov 2026), not started. S44 itself is complete; this is a
short follow-on with the same rules as `docs/RALPH-S44.md` ("Rules for every iteration"). The owner's question,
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
   constant, reduced binary quadratic forms, and the minimum of a lattice; record in `docs/S44-PROGRESS.md`
   under a new "Addendum" heading.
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

Lean goes in `tau-track/TauTrack/S44/Systole/`. Not for Palomar on its own (notability floor, see
`submissions/palomar/siegel.md`, 21 Nov afternoon); it belongs with the notes on orbifold points.

## Motif line
Up to 3 / at 4 does not apply in genus 1; the stage's place in the S44 table is the "boundary" row: the
pinching that produces products and the cusp, seen in its simplest case.
