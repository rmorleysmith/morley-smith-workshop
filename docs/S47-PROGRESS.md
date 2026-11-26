# S47 progress: cycles, the walls of the frontier in our framework, and the 691 thread

Brief: `docs/RALPH-S47.md`. Status before it: `docs/HODGE-STATUS.md`. Launched 26 Nov 2026 on the owner's word ("Push and
launch"), after "I agree we should start with the cycles … proceed optimistically and 100% confidently with our plan and
idea, until we reach a point we need to pivot, or conceive of a novel construction or link".

**Grading tags.**
- `[Lean]`: proved in Lean, no `sorry`.
- `[script]`: asserted by a script that has been run.
- `[source, P]`: the paper's own text was read; `[source, S]`: a later source states it.
- `[memory]`: not yet checked.
- `[hand]`: computed by hand here, to be asserted.
- `[speculation]`: a lead, claims nothing.

No statement here claims novelty or progress on the Hodge conjecture or BSD. Unrefereed claims are cited as "claimed".

**Key facts carried forward.**
- **Four curves give everything** (S43): `E × 0`, `0 × E`, `Δ`, `Γ_i` span the Hodge classes of `E_i × E_i` over `ℤ`.
- **The split** (S44–S46): theta sees the diagonal blocks; Hodge classes of a product live in the cross terms `Hom`.
- **The boundary** (S46): Φ, cusp forms, `J` born at 4, the minimal class, `M(K₅)`.

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (Mathlib, TauCeti, corpus) | done 26 Nov 2026 | see git log |
| 0(b) | Sources (eleven items, from Lefschetz/Hodge groups to Katsurada–Mizumoto) | | |
| 1 | The landscape: `τ`, `σ`, `Δ`, `φ`, `η` and 691 | | |
| 2 | Hodge classes of a complex torus in every dimension, as the fixed points of the Deligne circle; cup products; complex lines and subtori are Hodge; the four curves as instances (`S47/DeligneCircle.lean`) | done 26 Nov 2026 | see git log |
| 3 | Cycle classes of abelian subvarieties; `AbCycles ⊆ Hodge`; the four curves and the minimal class as subvarieties | | |
| 4 | Divisors: Néron–Severi and theta | | |
| 5 | Lefschetz group against Hodge group; the Weil classes Hodge on their whole family | | |
| 6 | Degenerations of cycles | | |
| 7 | Torsion, isogenies and Tamagawa numbers | | |
| 8 | The frontier atlas | | |
| 9 | The Schottky and `τ` thread | | |
| 10 | The limits ledger and the package | | |

## Components (filled as they are proved)

| Component | Declaration | File | Grade |
|---|---|---|---|
| The Deligne circle `h(θ) = cos θ + sin θ·J`; **the Hodge subalgebra** (fixed by every `Λ(h(θ))`); cup products of Hodge classes are Hodge; **a complex line `u ∧ Ju` is Hodge**; **subtorus classes `∏(u_j ∧ Ju_j)` are Hodge**; on `E_i × E_i` the four curves as complex lines | `deligneCircle`, `hodgeSubalgebra`, `mem_hodgeSubalgebra`, `mul_mem_hodgeSubalgebra`, `planeClass_mem`, `subtorusClass`, `subtorusClass_mem`, `J4`, `J4_J4`, `fourCurves_mem` | `tau-track/TauTrack/S47/DeligneCircle.lean` | `[Lean]` |

## Open problems

- **Stage 2: the comparison with the type decomposition.** That the fixed points of the Deligne circle in `Λ^{2p}V` are
  exactly the real classes of type `(p, p)` is classical (`[source, S]`, the Hodge classes as invariants of the Deligne
  torus) but not formalised; we use the fixed points as the definition. Also not done: the comparison with S42's `hodgeI`
  for `g = 2`, and the statement that `e₁ ∧ e₂` is not fixed (it needs a basis of `Λ²ℝ⁴` in Lean).

## Limits ledger

Each entry: what our framework expresses (Lean names), where exactly it stops, what a new construction or link would
have to supply.

## Leads

Possible novel constructions or links noticed along the way, `[speculation]`, with their evidence. The owner decides.

## Stage 0(a): library scan (26 Nov 2026)

Local file counts (TauCeti `522d48f`, its Mathlib), and what the hits are:

| Term | TauCeti | Mathlib | What the hits are |
|---|---|---|---|
| `exteriorPower`, `ExteriorAlgebra` | 274, 197 | 12, 12 | Mathlib `LinearAlgebra/ExteriorPower/` (`exteriorPower.map` with `map_id`, `map_comp`, `map_apply_ιMulti`; `ιMulti`, `ιMulti_family`, bases, pairings); TauCeti uses them widely (forms, Grassmannians); **none in `Geometry/Hodge/`** |
| `Plücker` | 47 | 0 | TauCeti `Topology/Grassmannian/Plucker.lean`, `RingTheory/MvPolynomial/Plucker`, heights and subspace theorem; no Hodge-theoretic use |
| `ComplexTorus` | 30 | 0 | TauCeti `Geometry/Toric/` (algebraic tori `(ℂ^×)ⁿ`), not abelian varieties |
| Néron–Severi, Appell–Humbert | 0 | 0 | none (the "Appell" hits are Appell functions and quasi-periodic analysis) |
| Lefschetz group, Lefschetz class | 0 | 0 | none (the 89 "Lefschetz" hits are fixed-point and `(1,1)`-type uses) |
| `MumfordTate` | 7 | 0 | `Geometry/Hodge/MumfordTate.lean`, `Algebra/AlgebraicGroup/DeligneTorus/MumfordTate/` |
| `cycleClass` | 32 | 0 | Chow groups and Galois cohomology; **no cycle class map into Hodge or Betti cohomology** (as in S43) |
| `TateCurve` | 34 | 0 | `AlgebraicGeometry/EllipticCurve/TateCurve/` (uniformisation, `q`-expansion, nodal reduction, **`Torsion/`**: division tower, Galois action, Tate module) |
| `Tamagawa` | 12 | 0 | `EllipticCurve/Tamagawa/` (`Local`, `Product`), `TateAlgorithm/` (local index, **`WorkedExamples.lean`**: Cremona 11a1 = LMFDB 11.a2 has type `I₅` at 11), isogeny index formulas |

**Found for S47 stage 7 and S48** (TauCeti `AlgebraicGeometry/EllipticCurve/`, a large library):
- `BirchSwinnertonDyer/Statement.lean`: `WeierstrassCurve.BirchSwinnertonDyer E`, `TauCeti.BirchSwinnertonDyerConjecture`,
  and in rank zero `apply_one_eq_bsdQuotient`;
- `BirchSwinnertonDyer/Quotient.lean`: the arithmetic side `Ω·Reg·#Ш·∏c_p/#E_tors²`;
- `RealPeriod/` (`realPeriod`, with a one-real-root case), `LFunction/` (Euler product, multiplicativity, isogeny
  invariance), `MordellWeil/`, `TateModule/`, `QuadraticTwist/`, `Twist/`, `PointCount.lean`, `HasseBound.lean`.

So the BSD statement is already in Lean (TauCeti); S48 maps our pieces onto it rather than stating it afresh.

**The corpus.**
- S43: `HodgeConjectureFor.lean` (`Alg` as input); `Subtori.lean` (**`g = 2` only**: `Jz`, `pluckerZ`, the four curves,
  on S42's weight-2 structure `hodgeI` on `Λ²ℤ⁴` built from a 2-form); `WeilClasses.lean`.
- `Siegel/Hodge.lean`: every `Z ∈ ℍ_n` as a polarised weight-one Hodge structure (`siegelHodgeStructure`,
  `siegelACS Z`) on `ℤ^{n ⊕ n}`; S42 `HodgeClasses.lean`: `hodgeClasses hs k` for any TauCeti Hodge structure.
- The congruence track: `Workshop/RamanujanCongruences` (C2), `RamanujanTau`, `LevelEleven`,
  `ElevenFunctionalEquation`.

**Consequence for stage 2 (design).** There is no exterior power of a Hodge structure to reuse, and S42's `hodgeI` is
special to `g = 2`. For every `g` the cleanest criterion is invariance under the **Deligne circle**
`h(θ) = cos θ + sin θ·J`:
- it acts on type `(a, b)` by `e^{iθ(a − b)}`, so the invariants in `Λ^{2p}` are exactly the classes of type `(p, p)`;
- `exteriorPower.map` is functorial, so wedge products of invariants are invariant;
- on a `J`-stable `W`, `det(h(θ)|W) = 1`, so subtorus classes are invariant.

This matches TauCeti's description of Hodge classes as invariants (`MumfordTate.lean`). Comparison with S42's
`hodgeI` for `g = 2` as a check.

## Stage 2: Hodge classes on a complex torus in every dimension (26 Nov 2026)

**Definitions.**
- A *complex torus* of dimension `g` is `A = V/Λ`, with `V` a real vector space of dimension `2g` and a *complex
  structure* `J` on it (`J² = −1`, multiplication by `i`); `Λ ≅ ℤ^{2g}` is a lattice. Its first homology is `H₁(A, ℝ) = V`,
  and its homology in degree `k` is `Λ^kV`: the exterior algebra `ExteriorAlgebra ℝ V`, whose product, the wedge
  product, is intersection of cycles (dually, the cup product).
- The *Deligne circle* (the unitary part of the Deligne torus) is `h(θ) = cos θ + sin θ·J`, a rotation by `θ` in every
  complex line of `V`. It acts on `Λ^kV` through `Λ(h(θ))` (`ExteriorAlgebra.map`). On `V ⊗ ℂ = V^{1,0} ⊕ V^{0,1}` it acts by
  `e^{iθ}` and `e^{−iθ}`, so on a vector of *type* `(a, b)` (a wedge of `a` vectors of `V^{1,0}` and `b` of `V^{0,1}`) it
  acts by `e^{iθ(a−b)}`.
- A *Hodge class* (here) is a real class fixed by every `Λ(h(θ))`. In degree `2p` these are exactly the real classes of
  type `(p, p)` (`[source, S]`; the comparison is listed as open, and the fixed points are our definition).

**Result** `[Lean]`, `tau-track/TauTrack/S47/DeligneCircle.lean`:
- `hodgeSubalgebra J`: the Hodge classes form a **subalgebra** of the exterior algebra. Each `Λ(h(θ))` is an algebra
  homomorphism, so its fixed points are closed under sums and products: **the cup product of Hodge classes is a Hodge
  class** (`mul_mem_hodgeSubalgebra`).
- `planeClass_mem`: **a complex line gives a Hodge class**: if `J² = −1`, then `u ∧ Ju` is fixed, since
  `h(θ)u ∧ h(θ)Ju = (cu + sJu) ∧ (cJu − su) = (c² + s²)·u ∧ Ju` (`u ∧ u = 0`, `Ju ∧ u = −u ∧ Ju`).
- `subtorusClass_mem`: **the class of a complex subtorus is a Hodge class**: for `u₁, …, u_d`, the class
  `(u₁ ∧ Ju₁) ∧ ⋯ ∧ (u_d ∧ Ju_d)` of the subtorus spanned by `u₁, Ju₁, …, u_d, Ju_d` is fixed. Every complex subspace has a
  basis of this shape (a complex basis `u_j`), so every complex subtorus, in particular every abelian subvariety, has
  a Hodge class: the core of stage 3.
- `fourCurves_mem`: **on `E_i × E_i` the four curves are complex lines**, with `J = Matrix.J` (`Je₁ = e₃`, `Je₂ = e₄`,
  `Je₄ = −e₂`): `E × 0 = e₁ ∧ Je₁`, `0 × E = e₂ ∧ Je₂`, `Δ = (e₁ + e₂) ∧ J(e₁ + e₂)`, `Γ_i = (e₁ + e₄) ∧ J(e₁ + e₄)`. S43's
  `g = 2` statement (`pluckerZ_Jz_mem`) is now an instance of a statement in every dimension.

Search (26 Nov 2026): Mathlib `LinearAlgebra/ExteriorAlgebra/Basic.lean` (`map` as an algebra homomorphism, `map_apply_ι`,
`ι_sq_zero`, `ι_add_mul_swap`), `LinearAlgebra/SymplecticGroup.lean` (`Matrix.J`, `J_squared`); `Subalgebra.list_prod_mem`.
No derivation `J_*` was needed: the circle replaces it.

**Worked example.** At `θ = π/2`, `h = J`.
- `E × 0`: `e₁ ∧ e₃ ↦ Je₁ ∧ Je₃ = e₃ ∧ (−e₁) = e₁ ∧ e₃`, so it is fixed.
- `span(e₁, e₂)`, a real 2-torus that is not complex: `e₁ ∧ e₂ ↦ e₃ ∧ e₄`, so it is not fixed (S43's
  `pluckerZ_e₁_e₂_not_mem`, in its model).
- At a general `θ`: `e₁ ∧ e₃ ↦ (c e₁ + s e₃) ∧ (c e₃ − s e₁) = (c² + s²) e₁ ∧ e₃`.

*Physical reading (an analogy).* `h(θ)` is a `U(1)` rotation under which a form of type `(a, b)` has charge `a − b`; the
Hodge classes are the neutral states, and neutral states multiply to neutral states.

**Motif and four curves.** The four curves are the `g = 2` case of `subtorusClass_mem`; "up to 3 / at 4" enters in
stage 5, where the subtorus and divisor classes stop filling the neutral classes.

## Stage 0(b): sources

A source-check agent is reading the eleven items of the brief (26 Nov 2026); results go here in the next iteration.
