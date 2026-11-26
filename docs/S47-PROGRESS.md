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
| 0(b) | Sources (eleven items, from Lefschetz/Hodge groups to Katsurada–Mizumoto), graded in `docs/S47-SOURCES.md`; six corrections recorded | done 26 Nov 2026 | see git log |
| 1 | The landscape: `τ`, `σ`, `Δ`, `φ`, `η` and 691 | | |
| 2 | Hodge classes of a complex torus in every dimension, as the fixed points of the Deligne circle; cup products; complex lines and subtori are Hodge; the four curves as instances (`S47/DeligneCircle.lean`) | done 26 Nov 2026 | see git log |
| 3(a) | Classes of abelian subvarieties: images, graphs, Pontryagin products; **`AbCycles ⊆ Hodge`**; the axis curves of `E_i^g` (`S47/Subvarieties.lean`) | done 26 Nov 2026 | see git log |
| 3(b) | The minimal class in homology: **`γ^{g−1} = (g−1)!·[Θ]`** for the axis-curve sum `γ`, `γ^g = g!·[E^g]`, all `e_m(ν)` Hodge (`S47/MinimalClassHomology.lean`); closes S46's `[hand]` identification | done 26 Nov 2026 | see git log |
| 4 | Divisors: in degree 2 circle-invariance = the Riemann condition `E(Jx, Jy) = E(x, y)`; the divisor (Lefschetz) algebra; the product polarisation of `E_i^g` (`S47/Divisors.lean`); ledger entries L1, L2 | done 26 Nov 2026 | see git log |
| 5(a) | Lefschetz group against Hodge group on nine test-beds, exact (`scripts/numerics/lefschetz_hodge.py`): divisor algebra = Lefschetz invariants everywhere; **on these test-beds the exceptional classes are the Weil classes**, 2 in `H⁴` of the Weil fourfold and 2 in `H⁶` of the Weil sixfold; ledger L3 | done 26 Nov 2026 | see git log |
| 5(b) | Lean: **a `K`-linear map of `K`-trace zero kills the `K`-determinant**; every member of the family has `K`-trace `i(p − q)`; **the Weil classes are fixed by stage 2's Deligne circle on every member iff the signature is `(p, p)`** (`S47/WeilFamily.lean`) | done 26 Nov 2026 | see git log |
| 6 | Degenerations of cycles | | |
| 7 | Torsion, isogenies and Tamagawa numbers | | |
| 8 | The frontier atlas | | |
| 9 | The Schottky and `τ` thread | | |
| 10 | The limits ledger and the package | | |

## Components (filled as they are proved)

| Component | Declaration | File | Grade |
|---|---|---|---|
| **A `K`-linear map of `K`-trace zero kills the `K`-determinant** (`d/dt det((1 + tR)A)|₀ = tr R·det A`); the family `PJ₀P⁻¹` of signature `(p, q)`: complex structures, `K`-trace `i(p − q)`, in `su(H)` iff `p = q`; `det_K(cos θ + sin θ·J) = e^{iθ(p−q)}`; **the Weil classes `Re ω`, `Im ω` are fixed by the Deligne circle of every member iff `p = q`** | `det_one_add_smul_eq_eval`, `hasDerivAt_det_one_add_smul_mul`, `hasDerivAt_det_of_trace_eq_zero`, `sigEigen`, `J0`, `J0_mul_J0`, `trace_J0`, `Jfam`, `Jfam_mul_Jfam`, `trace_Jfam`, `trace_Jfam_eq_zero_iff`, `circleMat`, `exp_mul_I_ofReal`, `exp_neg_mul_I_ofReal`, `det_circleMat_J0`, `det_circleMat_Jfam`, `det_circleMat_Jfam_eq_exp`, `det_circle_eq_one_iff`, `weilForm`, `weilForm_mulVec`, `Jreal`, `Jreal_Jreal`, `deligneCircle_Jreal`, `weilForm_circle_iff`, `weilClasses_circle_iff` | `tau-track/TauTrack/S47/WeilFamily.lean` | `[Lean]` |
| **Hodge against Lefschetz, nine test-beds**: divisor algebra = `𝔩`-invariants in every degree; exceptional classes only on the Weil fourfold `(2,2)` (`H⁴`) and sixfold `(3,3)` (`H⁶`), spanned with `γ^{n/2}` by `Re w`, `Im w`; `J ∈ su(H)` iff `p = q` | `run` (asserts A–F) | `scripts/numerics/lefschetz_hodge.py` | `[script]` |
| **In degree 2, circle-invariance ⇔ `E(Jx, Jy) = E(x, y)`** (the Riemann condition); the divisor (Lefschetz) algebra `⊆` Hodge; the product polarisation of `E_i^g` is of Riemann type, positive, circle-invariant | `IsRiemannType`, `isRiemannType_iff_circle`, `degTwo`, `divisorAlg`, `divisorAlg_le_hodge`, `stdForm`, `Jg_apply_inl`, `Jg_apply_inr`, `isRiemannType_stdForm`, `stdForm_self_J`, `stdForm_circle` | `tau-track/TauTrack/S47/Divisors.lean` | `[Lean]` |
| The axis classes generate a commutative subalgebra; **`γ^m = m!·e_m(ν)`**, **`γ^{g−1} = (g−1)!·[Θ]`** (the theta divisor of `E_i^g` as the divided Pontryagin power of the curve class), `γ^g = g!·ν₀⋯ν_{g−1}`; every `e_m(ν)` is Hodge | `axisAlg`, `axisAlg_isMulCommutative`, `axisClass'`, `axisClass'_sq`, `esymmClass`, `sum_axisClass_pow`, `sum_axisClass_pow_pred`, `sum_axisClass_pow_top`, `axisAlg_le_hodge`, `esymmClass_mem` | `tau-track/TauTrack/S47/MinimalClassHomology.lean` | `[Lean]` |
| Images (`f ∘ J_A = J_B ∘ f` carries subtorus classes to subtorus classes); products and graphs of homomorphisms; the Pontryagin product of subtorus classes; **`AbCycles` (generated by subtorus classes) `⊆` Hodge**; the axis curves `ν_k = e_k ∧ Je_k` of `E_i^g`: Hodge, square-zero, commuting | `map_subtorusClass`, `prodMap_prodMap`, `graphClass`, `prodMap_graph`, `graphClass_mem`, `subtorusClass_append`, `abCycles`, `abCycles_le_hodge`, `Jg`, `Jg_inl`, `axisClass`, `axisClass_mem`, `axisClass_mul_self`, `ι_mul_ι_commute`, `axisClass_comm`, `sum_axisClass_mem` | `tau-track/TauTrack/S47/Subvarieties.lean` | `[Lean]` |
| The Deligne circle `h(θ) = cos θ + sin θ·J`; **the Hodge subalgebra** (fixed by every `Λ(h(θ))`); cup products of Hodge classes are Hodge; **a complex line `u ∧ Ju` is Hodge**; **subtorus classes `∏(u_j ∧ Ju_j)` are Hodge**; on `E_i × E_i` the four curves as complex lines | `deligneCircle`, `hodgeSubalgebra`, `mem_hodgeSubalgebra`, `mul_mem_hodgeSubalgebra`, `planeClass_mem`, `subtorusClass`, `subtorusClass_mem`, `J4`, `J4_J4`, `fourCurves_mem` | `tau-track/TauTrack/S47/DeligneCircle.lean` | `[Lean]` |

## Open problems

- **Stage 2: the comparison with the type decomposition.** That the fixed points of the Deligne circle in `Λ^{2p}V` are
  exactly the real classes of type `(p, p)` is classical (`[source, S]`, the Hodge classes as invariants of the Deligne
  torus) but not formalised; we use the fixed points as the definition. Also not done: the comparison with S42's `hodgeI`
  for `g = 2`, and the statement that `e₁ ∧ e₂` is not fixed (it needs a basis of `Λ²ℝ⁴` in Lean).

## Limits ledger

Each entry: what our framework expresses (Lean names), where exactly it stops, what a new construction or link would
have to supply.

- **L1. Our cycles are linear** (stage 4).
  - *What we express.* Classes of complex subtori and their Pontryagin products (`abCycles`), and the algebra generated
    by degree-2 Hodge classes (`divisorAlg`). Both consist of Hodge classes (`abCycles_le_hodge`,
    `divisorAlg_le_hodge`).
  - *Where it stops.* A *simple* abelian variety has no abelian subvarieties but `0` and itself. If moreover
    `End = ℤ`, then `NS = ℤθ` (`[source, S]`), and our cycle algebra is `ℚ[θ]`: the powers of one divisor. For a very
    general ppav that is all the Hodge classes (the Hodge group is all of `Sp`, `[source, S]`), so rationally there is no
    wall there. The wall appears when `End` is larger and the Hodge group is smaller than the Lefschetz group (stage 5,
    the Weil classes).
  - *What a new construction must supply.* Cycles that are not linear: curves in an abelian variety that are not
    subtori (the Abel–Jacobi curve of a Jacobian), images of curves under maps, zero loci of sections of vector
    bundles, sheaves (Markman's secant sheaves). Our framework has no source of non-linear cycles.
- **L2. The integral minimal class** (stage 4).
  - *What we express.*
    - Rationally, `θ^{g−1}/(g−1)!` lies in `ℚθ^{g−1}`, so the rational Hodge conjecture for it is trivial.
    - On products of elliptic curves the curve class is integral and effective: the axis curves
      (`sum_axisClass_pow_pred`, stage 3(b)).
  - *Where it stops.*
    - On a very general ppav of dimension `≥ 4` the minimal class is claimed not to be algebraic
      (Engel–de Gaay Fortman–Schreieder, unrefereed).
    - Our homology is `Λ^*V` over `ℝ`, which forgets the lattice. Integrality is invisible to the rational machinery,
      so this wall is invisible to it.
  - *What would be needed.*
    - An integral cycle class map: `Λ^*Λ` over `ℤ`, with the classes of curves as lattice vectors.
    - A source of curves.
    - The obstruction itself lives at the boundary (S46 stage 7(a), `M(K₅)`).
- **L3. The exceptional classes** (stage 5(a)).
  - *What we express.*
    - Lean: subtorus classes (`abCycles`) and the divisor algebra (`divisorAlg`), both inside the Hodge classes.
    - Script: the Hodge classes are the `𝔥`-invariants and the divisor algebra is exactly the `𝔩`-invariants
      (`lefschetz_hodge.py`, B). On products of elliptic curves and on CM surfaces the two agree in every degree.
  - *Where it stops.*
    - On the generic Weil fourfold of signature `(2,2)` (simple, `End⁰ = ℚ(i)`, `[source, S]`), `H⁴` has 3 Hodge
      dimensions against 1 divisor dimension (`θ²`). The 2 missing are `Re w`, `Im w`. The sixfold `(3,3)` repeats this
      in `H⁶`.
    - The cause is one dimension of Lie algebra. `𝔩 = u(H)` has the centre `ℚM`, which `𝔥 = su(H)` lacks, and `M` acts
      on `w` by `n i`. Divisors are invariants of the bigger group, so they cannot reach `w`.
    - `abCycles` is smaller still. A simple abelian variety has no subtori but `0` and itself.
    - At the CM point `E_i⁴` the same classes are products of divisors (E), built from the four curves (S43 stage 6).
      So the wall is not a missing class but a missing *family* of cycles: something algebraic on every member that
      specialises to the four-curve expression.
    - **Not every wall is a Weil class.**
      - On `X²` for a Mumford fourfold `X` (`End = ℤ`, `Hdg` a `ℚ`-form of `SL₂³`) the exceptional classes are not of
        Weil type (Moonen–Zarhin, Thm 0.1(iii), `[source, P]`).
      - There the Hodge group is not cut out by endomorphisms at all, so no `End`-based test-bed of ours can see it.
        Stage 8 places it in the atlas.
  - *What a new construction must supply.*
    - Either cycles on the generic member: Schoen's, or Markman's secant sheaves. Both our test-beds are *split* Weil
      type:
      - `det H = (−1)^{n/2}`, which is the discriminant `(−1)^{n/2}` in Markman's convention `det H ∈ ℚ^×/Nm K^×`;
      - so their Weil classes are algebraic (Markman, arXiv:2502.03415, Thm 1.5.1 for sixfolds, Cor. 1.6.1 for
        fourfolds, `[source, P]`).
    - The non-split sixfold `H = diag(1, 1, 3, −1, −1, −1)` (`det −3`, not a norm class) is open in the refereed
      literature (Mostaed, arXiv:2603.20268), and claimed in an unrefereed, primarily AI-generated Hexagon item
      (2610.00477). See `docs/S47-SOURCES.md`, item 2.
    - Or a way to spread the CM-point expression across the family. The Hodge side is now a theorem: the Weil classes
      are fixed by the circle of every member iff `p = q` (stage 5(b), `weilClasses_circle_iff`). The algebraic side is
      what the framework does not have: a relative cycle over the family, i.e. the variational Hodge conjecture for
      this family.

## Leads

Possible novel constructions or links noticed along the way, `[speculation]`, with their evidence. The owner decides.

- **"At 4", twice** (stage 5(a)) `[speculation]`.
  - Exceptional classes first become possible in `H⁴` of fourfolds. By hard Lefschetz with `θ`, every Hodge class in
    `H^{2p}` with `p ≤ 1` or `p ≥ g − 1` is a polynomial in divisors (`[hand]`, hard Lefschetz `[source, S]`), so `g ≥ 4`
    is needed.
  - The Schottky form `J` is born at genus 4 (S46).
  - Both are "first dimension where quadratic data stop sufficing". Whether there is more than the shared number here is
    open; no mechanism linking them is known to us.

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
  and its homology in degree `k` is `Λ^kV`: the exterior algebra `ExteriorAlgebra ℝ V`. Its product, the wedge product,
  is the *Pontryagin product* on homology (the class of the sum `X + Y` of two cycles under the group law, e.g.
  `[E × 0] ∧ [0 × E] = [E × E]`). The intersection product is the cup product on cohomology `Λ^*V^*`, the dual exterior
  algebra, where every statement below holds with the transposed `J`. (Corrected in stage 3: the first version of this
  entry called the wedge product on homology the intersection product.)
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

**Failure recorded.** The first version of this entry and of the file's docstring called the wedge product on homology
the intersection product; it is the Pontryagin product (corrected in stage 3, no theorem affected).

**Motif and four curves.** The four curves are the `g = 2` case of `subtorusClass_mem`; "up to 3 / at 4" enters in
stage 5, where the subtorus and divisor classes stop filling the neutral classes.

## Stage 3(a): classes of abelian subvarieties (26 Nov 2026)

**Definitions.**
- An *abelian subvariety* (old: "abelian subvariety", a complex subtorus that is algebraic) of `A = V/Λ` is `W/(W ∩ Λ)` for a
  real subspace `W ⊆ V` that is `J`-stable (a complex subspace) and rational (spanned by lattice vectors). Its homology
  class is the top wedge of `W`. Choosing a complex basis `u₁, …, u_d` of `W` (so `u₁, Ju₁, …, u_d, Ju_d` is a real basis),
  the class is `subtorusClass J [u₁, …, u_d]` up to a non-zero scalar.
- A *homomorphism* `φ : A → B` of complex tori is, on `H₁`, a linear map with `φ ∘ J_A = J_B ∘ φ`. Its *graph* is
  `{(x, φx)} ⊂ A × B`, and its *image* is `φ(A) ⊂ B`.
- The *Pontryagin product* on `H_*(A) = Λ^*H₁` is the wedge product: the class of `X + Y = {x + y}` under the group law.

**Result** `[Lean]`, `tau-track/TauTrack/S47/Subvarieties.lean`:
- `map_subtorusClass`: **images**: the pushforward along a homomorphism carries the class of the subtorus spanned by `us`
  to the class of the subtorus spanned by `φ(us)`.
- `graphClass_mem`: **the graph of a homomorphism has a Hodge class**: it is spanned by the vectors `(u, φu)`, and
  `J_A × J_B` carries `(u, φu)` to `(J_Au, φ(J_Au))` (`prodMap_graph`), with `(J_A × J_B)² = −1` (`prodMap_prodMap`).
- `subtorusClass_append`: the subtorus spanned by `us ++ vs` (the sum of two subtori) has class the Pontryagin product.
- `abCycles_le_hodge`: **the algebra `AbCycles` generated by the classes of complex subtori consists of Hodge
  classes**. For these cycles, the hypothesis "cycle classes are Hodge" (`hAlgHodge` in S43's `FermatInstances.lean`) is
  now a theorem.
- On `E_i^g` (`J = Matrix.J`, `Je_k = e_{g+k}`): the axis curve `0 × ⋯ × E × ⋯ × 0` has class `ν_k = e_k ∧ Je_k`
  (`axisClass_eq_subtorusClass`), which is Hodge (`axisClass_mem`); `ν_k ∧ ν_k = 0` (`axisClass_mul_self`); and the `ν_k`
  commute (`axisClass_comm`, from `ι_mul_ι_commute`). The sum `γ = ∑ν_k` is Hodge (`sum_axisClass_mem`).

**Not yet (stage 3(b)).** The minimal class: S46's ring identity `(∑x_i)^m = m!·e_m(x)` needs a commutative ring, and the
exterior algebra is not one; the `ν_k` commute, so the identity holds, but Mathlib (this pin) has no "commuting elements
generate a commutative subring" constructor (`adjoinCommRingOfComm` is absent). Next: a commuting version of the
identity, giving in homology `[Θ] = γ^{g−1}/(g−1)!` (the Pontryagin form of Poincaré's formula on a product).

**Worked example.** On `E_i × E_i`:
- `[E × 0] ∧ [0 × E] = e₁ ∧ e₃ ∧ e₂ ∧ e₄ = −e₁ ∧ e₂ ∧ e₃ ∧ e₄`, the fundamental class up to orientation: the sum of the two
  axis curves is the whole surface.
- The graph of `i` is spanned by `(e₁, ie₁) = e₁ + e₄`, with `J(e₁ + e₄) = e₃ − e₂`; its class
  `(e₁ + e₄) ∧ (e₃ − e₂)` is `classGraphI` of S43.
- Pushing the diagonal forward under `1 × [i]` gives `Γ_i` (S46 stage 6(a) used this automorphism).

*Physical reading (an analogy).* Subtori are the "flat branes" of a torus: linear, wrapped on sublattices, and supersymmetric
(Hodge) exactly when they are complex. Sums of branes (Pontryagin products) stay flat; what they cannot produce is a
curved brane, the first wall (stage 5, ledger).

**Motif and four curves.** The four curves are now four subtorus classes (two axis curves, the diagonal as the graph of
`1`, the graph of `i`) in a statement valid in every dimension. "Up to 3 / at 4": the algebra `AbCycles` is what stage 5
compares with the Hodge ring; in dimension 4 the Weil classes are outside it.

## Stage 3(b): the minimal class in homology on `E_i^g` (26 Nov 2026)

**Definitions.**
- On `E_i^g`, the **axis curve** `E_k = 0 × ⋯ × E × ⋯ × 0` has homology class `ν_k = e_k ∧ Je_k ∈ H₂`. The **curve class**
  `γ = ν₁ + ⋯ + ν_g` is the class of `E₁ ∪ ⋯ ∪ E_g`, the minimal-class curve of the product polarisation.
- The **theta divisor** of the product polarisation is `Θ = ∑_k {x_k = 0}`. Its homology class is `∑_k ∏_{j≠k} ν_j`
  (the divisor `{x_k = 0}` is the subtorus `∏_{j≠k} E_j`), which is the elementary symmetric function `e_{g−1}(ν)`.
- `γ^m` is the `m`-th Pontryagin power. `e_m(ν) = ∑_{|t| = m} ∏_{k∈t} ν_k` is the sum of the classes of the `m`-dimensional
  coordinate subtori `∏_{k∈t} E_k`.

**Result** `[Lean]`, `tau-track/TauTrack/S47/MinimalClassHomology.lean`:
- `axisAlg_isMulCommutative`: the subalgebra generated by the `ν_k` is commutative, by Mathlib's
  `Algebra.isMulCommutative_adjoin`, since the `ν_k` commute (stage 3(a)). Inside it S46's ring identity
  (`pow_sum_eq_factorial_mul_esymm`) applies.
- `sum_axisClass_pow`: **`γ^m = m!·e_m(ν)`** for every `m`.
- `sum_axisClass_pow_pred`: **`γ^{g−1} = (g−1)!·[Θ]`**: the theta divisor is the `(g−1)`-th divided Pontryagin power
  of the curve class. This is the homology (Pontryagin) form of Poincaré's formula on a product of elliptic curves, dual
  to S46's cohomological `θ^{g−1}/(g−1)! = ∑` axis curves (`[source, S]` for the duality). **It closes S46's `[hand]`
  identification**: the classes are now the classes of explicit subtori (`axisClass_eq_subtorusClass`), not vectors
  identified with curves by hand.
- `sum_axisClass_pow_top`: `γ^g = g!·ν₁⋯ν_g`, `g!` times the fundamental class.
- `esymmClass_mem`: every `e_m(ν)`, the theta divisor included, is a Hodge class: it lies in `AbCycles`.

**Worked example** (`g = 3`, `E_i³`). `γ = ν₁ + ν₂ + ν₃`.
- `γ² = 2(ν₁ν₂ + ν₁ν₃ + ν₂ν₃)`: twice the class of the theta divisor `E₁×E₂×0 + E₁×0×E₃ + 0×E₂×E₃`. The square terms
  vanish, and each cross term appears twice.
- `γ³ = 6·ν₁ν₂ν₃`: `3!` times the fundamental class.
- In the cohomology dual (S46, `θ = ω₁ + ω₂ + ω₃`): `θ²/2! = ω₁ω₂ + ω₁ω₃ + ω₂ω₃`, the three axis curves.

*Physical reading (an analogy).* Pontryagin powers of the curve class sweep out the torus: one copy of each axis curve
added `g − 1` times gives the divisor, and `g` times fills the whole torus. The factorials count the orderings.

**Motif and four curves.** For `g = 2`, `γ = [E × 0] + [0 × E] = θ`: two of the four curves, the minimal class of
S46 stage 5, now `[Lean]` as subtorus classes in every dimension. "Up to 3 / at 4": on products of elliptic curves the
minimal class is always effective; its failure belongs to the very general ppav (stage 8(c), the integral wall).

## Stage 4: divisors, Riemann forms and the divisor algebra (26 Nov 2026)

**Definitions.**
- A *divisor* on `A` is a formal sum of hypersurfaces. Its *first Chern class* (old: "the characteristic class of the
  line bundle") lies in `H²(A, ℤ) = Λ²Λ^*`, an integral alternating form `E` on `V`.
- `E` is *of Riemann type* if `E(Jx, Jy) = E(x, y)` (it is of Hodge type `(1,1)`). A *Riemann form* (old: "Riemann's
  bilinear relations") is one of Riemann type with `E(x, Jx) > 0` for `x ≠ 0`: a polarisation.
- The *Néron–Severi group* `NS(A)` is the group of first Chern classes of divisors. **Appell–Humbert** (Lefschetz `(1,1)`
  for tori): `NS(A)` = the integral alternating forms of Riemann type (`[source, S]`, Birkenhake–Lange §2.2; a named
  input here, not formalised).
- The *divisor algebra* (the *Lefschetz algebra*) is the subalgebra of `H^*(A)` generated by `NS(A)` under the cup
  product.

**Result** `[Lean]`, `tau-track/TauTrack/S47/Divisors.lean`:
- `isRiemannType_iff_circle`: **for `J² = −1`, an alternating (or any bilinear) form is fixed by the Deligne circle iff
  it is of Riemann type.** Proof:
  - At `θ = π/2`, `h = J`.
  - Conversely, expanding `E(cx + sJx, cy + sJy)` gives `c²E(x,y) + cs(E(x,Jy) + E(Jx,y)) + s²E(Jx,Jy)`. The cross
    term vanishes because `E(x, Jy) = E(Jx, J²y) = −E(Jx, y)`.

  So in degree 2, stage 2's definition of a Hodge class is the classical one.
- `divisorAlg`, `divisorAlg_le_hodge`: the divisor algebra (generated by degree-2 Hodge classes) consists of Hodge
  classes.
- `isRiemannType_stdForm`, `stdForm_self_J`: on `E_i^g` the product polarisation `E(x, y) = ∑(x_k y_{g+k} − x_{g+k} y_k)`
  is of Riemann type and positive, `E(x, Jx) = |x|²`. This is `θ`, the class of the theta divisor.

**The two recorded cases** (ledger L1, L2):
- On a simple abelian variety with `End = ℤ`, the cycle algebra is `ℚ[θ]`.
- The minimal class is rationally a multiple of `θ^{g−1}`, so its claimed failure is purely integral.

**Theta divisor and Riemann's theta function** (`[source, S]`, Mumford, *Tata Lectures on Theta I*; Birkenhake–Lange
§8). The polarisation `θ` is the first Chern class of a line bundle whose section is Riemann's theta function
`ϑ(z, Z) = ∑_{n∈ℤ^g} exp(πi nᵀZn + 2πi nᵀz)`. Its zero locus is the theta divisor. Our `Siegel/` theta series are the lattice
versions at `z = 0`, and the Riemann theta function in `z` is not in the corpus (`[hand]`).

**Worked example.**
- On `ℝ⁴ = H₁(E_i × E_i)` the alternating forms of Riemann type form a real space of dimension `4 = g²` (`[hand]`: it is
  `h^{1,1} = g²` for every `J`). It contains `θ = e₁* ∧ e₃* + e₂* ∧ e₄*`.
- `NS(E_i × E_i)` has rank 4, spanned by the four curves (S43). Picard number `ρ = 4 = g²` is the maximum, reached
  because `E_i` has CM. Asserted again in stage 5(a) (`[script]`), with `ρ(E_i⁴) = 16 = g²`.
- For `E × E′` with `E, E′` not isogenous, `ρ = 2` (`[script]`, stage 5(a), given the Hodge group `SL₂ × SL₂`,
  `[source, S]`).
- Check of the positivity formula: `E(x, Jx) = x₁² + x₂² + x₃² + x₄²`, e.g. `= 1` at `x = e₁`.

*Physical reading (an analogy).* A Riemann form is a magnetic flux on the torus compatible with its complex structure
(of type `(1,1)`). Positivity makes the lowest Landau level holomorphic, with theta functions as its ground states.

**Motif and four curves.** `θ = [E × 0] + [0 × E]` (S46) is the degree-2 class here; the four curves span `NS(E_i × E_i)`.
"Up to 3 / at 4": in dimension `≤ 3` the divisor algebra is the whole Hodge ring (stage 5, by the sources).

## Stage 5(a): where divisors stop, the Lefschetz group against the Hodge group (26 Nov 2026)

**Definitions.**
- The *Hodge group* `Hdg(A)` is the smallest algebraic subgroup of `GL(V)` over `ℚ` whose real points contain the Deligne
  circle `h(θ)` (stage 2). Its invariants in `Λ^{2p}V` are the rational Hodge classes (`[source, S]`).
- The *Lefschetz group* `L(A)`, in Murty's definition, is the identity component of the centraliser of `End⁰(A)` in
  `Sp(V, E)` (`[source, P]`, Murty 1984 §2). Endomorphisms are Hodge classes in `End V`, so they commute with `Hdg(A)`,
  and hence `Hdg(A) ⊆ L(A)`. Milne's `L(A)` (Duke 96 (1999), Def. 4.3, Thm 4.4) adds a similitude factor and may be
  disconnected.
- **Theorem** (`[source, P]`): the divisor algebra is the algebra of Lefschetz invariants.
  - Murty, Lemma 3.6, with the connected `L`: `H^*(A^k)^L = 𝒟(A^k)` for `A` simple and **not of type III**.
  - Milne, Cor. 4.5, with his `L`: the same for every `A` and every power.
  - The two differ exactly at type III. There a class is fixed by the identity component but not by the whole
    centraliser (Milne, Remark 4.9; Murty, Thm 3.2).
  - No test-bed here has a type III factor, so the Lie-algebra computation is the right one.
- *Exceptional classes* are Hodge classes outside the divisor algebra. On `A` they exist iff `Hdg(A)` has more
  invariants than `L(A)` in `H^*(A)`.
- `Hdg(A) ⊊ L(A)` is not enough by itself.
  - Murty, Thm 3.1 (`[source, P]`): the Hodge ring of *every power* `A^k` is generated by divisors iff `A` has no
    type III factor and `Hdg = L`.
  - A Mumford fourfold has `Hdg ⊊ L` but no exceptional classes on `X`. It has exceptional classes on `X²`, and they
    are not of Weil type (Moonen–Zarhin, Math. Ann. 315 (1999), Thm 0.1(iii), `[source, P]`).

**Result** `[script]`, `scripts/numerics/lefschetz_hodge.py` (exact over `ℚ`, 0.4 s). Each Lie algebra is given by a
basis of rational matrices. `𝔩` is computed from `E` and `End⁰`. The invariants are computed in every even degree, and the
divisor algebra is generated from degree 2.

| Test-bed | `dim 𝔥` | `dim 𝔩` | Hodge `H⁰, H², …` | Lefschetz = divisor | Exceptional |
|---|---|---|---|---|---|
| `E_i × E_i` | 1 | 1 | 1, 4, 1 | same | none |
| `E_i⁴` | 1 | 1 | 1, 16, 36, 16, 1 | same | none |
| `E × E′` (no CM, not isogenous) | 6 | 6 | 1, 2, 1 | same | none |
| `E × E` (no CM) | 3 | 3 | 1, 3, 1 | same | none |
| `E_i × E_ρ` | 2 | 2 | 1, 2, 1 | same | none |
| simple CM surface, `K = ℚ(ζ₅)` | 2 | 2 | 1, 2, 1 | same | none |
| Weil fourfold, `ℚ(i)`, `(2,2)`, generic | 15 | 16 | 1, 1, **3**, 1, 1 | 1, 1, 1, 1, 1 | **2 in `H⁴`** |
| Weil-type fourfold, `(3,1)`, generic | 16 | 16 | 1, 1, 1, 1, 1 | same | none |
| Weil sixfold, `ℚ(i)`, `(3,3)`, generic | 35 | 36 | 1, 1, 1, **3**, 1, 1, 1 | all 1 | **2 in `H⁶`** |

Hodge groups quoted, not computed (`[source, S]`):
- `SL₂ × SL₂` for `E × E′`, and the diagonal `SL₂` for `E × E` (Imai);
- `SU(H)` for the generic Weil member of signature `(n, n)` (Weil 1977; van Geemen; Moonen–Zarhin);
- `U(H)` for signature `(3,1)`.

The CM tori, and every `𝔩`, are computed.

What the table says:
1. **Murty–Milne holds on every test-bed, as an equality of subspaces** (B). The divisor algebra is exactly the
   `𝔩`-invariants in every degree.
2. **On products of elliptic curves and on CM surfaces, Hodge = Lefschetz.** Every Hodge class is a polynomial in
   divisors. The Picard numbers come out as `ρ = 4, 16, 2, 3, 2, 2`.
3. **On these test-beds the exceptional classes are the Weil classes, and one Lie-algebra dimension causes them.**
   - `𝔩 = u(H)` and `𝔥 = su(H)` differ by the centre `ℚM`, the norm-one elements of `K` acting as scalars.
   - `M` acts on the `K`-determinant `w = w₁ ∧ ⋯ ∧ w_n` by `n i` (D), so `Re w`, `Im w` are invisible to `L` but
     invariant under `Hdg`.
   - For `p = q`, the Hodge classes in the middle degree are exactly `⟨γ^{n/2}, Re w, Im w⟩`.
4. **The signature condition is `J ∈ su(H)`.**
   - `Re w`, `Im w` are `su(H)`-invariant for *every* signature (D, including `(3,1)`).
   - They are Hodge only when the Hodge circle lies in `SU(H)`. Since `tr(MJ) = −2(p − q)`, that happens exactly when
     `p = q`.
   - This is the Lean content of stage 5(b), here checked numerically.
5. **At the CM point the wall disappears.** On `E_i⁴` the Weil classes of the `(2,2)` family lie in the span of products
   of the 16 divisors (E). They are exceptional on the generic member only.

**Why exceptional classes need `g ≥ 4`** (`[hand]`; Moonen–Zarhin 1999 state it in their introduction, `[source, P]`,
and prove more in §5.2: for `g ≤ 3`, `Hdg = L` and every power has its Hodge ring generated by divisors).
- Cup product with `θ^{g−2}` is an isomorphism of Hodge structures `H² → H^{2g−2}`, and it carries divisor classes to
  divisor classes.
- So every Hodge class in `H^{2p}` with `p ≤ 1` or `p ≥ g − 1` lies in the divisor algebra.
- Exceptional classes can occur only for `2 ≤ p ≤ g − 2`, first in `H⁴` of a fourfold.
- On a fourfold `X` itself the exceptional classes are Weil classes (Moonen–Zarhin, Thm 0.1, `[source, P]`). That
  includes the type III fourfolds, where `Hdg` is the full centraliser and yet Weil classes for every imaginary
  quadratic subfield of the quaternion algebra are needed.
- In dimension 5:
  - simple fivefolds have none (Tankeev);
  - non-simple fivefolds need pull-backs of Weil classes from quotient fourfolds (Moonen–Zarhin, Thm 0.2).
- This is the precise form of stage 4's "up to 3 / at 4".

**Worked example: the `(2,2)` Weil class at `E_i⁴`.**
- With `ε = (1, 1, −1, −1)`, the eigenvectors of `M` with eigenvalue `i` are `w₁ = e₁ − ie₅`, `w₂ = e₂ − ie₆`,
  `w₃ = e₃ + ie₇`, `w₄ = e₄ + ie₈`.
- `w = w₁ ∧ w₂ ∧ w₃ ∧ w₄` has 16 terms. `Re w` collects the terms with an even number of `e_{4+k}`, `Im w` those with an
  odd number.
- `J` (with `Je_k = e_{4+k}`) lies in `su(H)`, since `tr(MJ) = −2(2 − 2) = 0`. So `w` is Hodge at `E_i⁴`.
- Assert E places it in the divisor algebra there. S43 stage 6 wrote it out: `w = −(a + ib) ∧ (a′ + ib′)`, with
  `a = [E × 0] + [0 × E] − [Γ_i]` and `b = [Δ] − [E × 0] − [0 × E]` on the factor pairs: the four curves.

*Physical reading (an analogy, with the precise mathematics behind it).*
- The First Fundamental Theorem of invariant theory (Weyl, *The Classical Groups*, `[source, S]`) says:
  - the `GL_n`-invariants of vectors and covectors are generated by contractions;
  - the `SL_n`-invariants are generated by contractions and determinants.
- In colour language: under `U(3)` the singlets are mesons `q̄q`; under `SU(3)` the baryons `ε^{abc} q_a q_b q_c` join
  them. The extra `U(1)` in `U(3)` is baryon number, and it rotates every baryon.
- Here:
  - the divisors are the mesons, bilinears contracted by the hermitian form;
  - the Weil classes are the baryons, the `K`-determinant;
  - the centre `M` of the Lefschetz group is baryon number, acting on `w` by `n i`.
- The signature condition says the Hodge circle carries no baryon number. A Weil class is a Hodge class that is a baryon,
  not a meson.

**Motif and four curves.** At the CM point the four curves give everything: the exceptional classes become products of
four-curve classes. Along the family they cannot stay products of divisors. The one-dimensional centre of `U(H)` is the
whole difference. Ledger L3 records the wall.

## Stage 5(b): the Weil classes are Hodge on their whole family (26 Nov 2026)

**Definitions.**
- `K ⊗ ℝ = ℂ`, so `V = H₁(A, ℝ)` of a variety of Weil type is `ℂ^n` through the `K`-action, and every complex structure
  of the family is `ℂ`-linear (it commutes with `M`).
- In a `K`-basis the base complex structure of signature `(p, q)` is `J₀ = diag(i, …, i, −i, …, −i)`. The family is the
  set of conjugates `PJ₀P⁻¹`, `P` invertible and `K`-linear.
  - This conjugacy class contains the Weil family proper (members that also preserve the polarisation and are positive).
  - Everything below holds on the whole class.
- The **Weil form** is the `K`-determinant `ω = det_K`, complex-valued. Its real and imaginary parts are the two Weil
  classes, real alternating `n`-forms on `V`.
- *Hodge* is stage 2's definition: fixed by the Deligne circle `h(θ) = cos θ + sin θ·J` for every `θ` (on forms, as for
  the Riemann forms of stage 4).

**Result** `[Lean]`, `tau-track/TauTrack/S47/WeilFamily.lean`:
- `hasDerivAt_det_one_add_smul_mul`: **`d/dt det((1 + tR)A)|_{t=0} = tr R · det A`**. So `hasDerivAt_det_of_trace_eq_zero`:
  **a `K`-linear map of `K`-trace zero kills the `K`-determinant.**
  - `su(H)` kills `ω`.
  - The centre, `R = i·1` with trace `ni`, moves it at rate `ni`: stage 5(a)'s `D_M w = n i w`.
- `trace_Jfam`, `trace_Jfam_eq_zero_iff`: **every member has `K`-trace `i(p − q)`, so the family lies in `su(H)` iff
  `p = q`.** The real `tr(MJ) = −2(p − q)` of S43 and 5(a) is the same number.
- `det_circleMat_Jfam_eq_exp`: **`det_K(cos θ + sin θ·J) = e^{iθ(p−q)}` on every member.**
- `weilForm_circle_iff`, `weilClasses_circle_iff`: **the Weil classes are fixed by the Deligne circle of every member
  iff `p = q`.**
  - The statement uses stage 2's `deligneCircle` on the underlying real map (`deligneCircle_Jreal`).
  - `Jreal_Jreal` gives stage 2's hypothesis `J² = −1`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

**What it means.**
- The Hodge side of the variational picture for this family is a theorem: the Weil classes are Hodge at every point, not
  just at the CM point `E_i^n`.
- The same computation shows why the signature matters. The circle's determinant is `e^{iθ(p−q)}`: the "baryon number"
  of `PHYSICS-LINKS.md` A1 is `p − q`, and it vanishes exactly in signature `(p, p)`.
- What remains for the Hodge conjecture on this family is the algebraic side (ledger L3).

**Worked example.**
- `(p, q) = (2, 2)`, `P = 1`: `J₀ = diag(i, i, −i, −i)`, `h(θ) = diag(e^{iθ}, e^{iθ}, e^{−iθ}, e^{−iθ})`, determinant
  `e^{2iθ}e^{−2iθ} = 1`.
- So `ω(h(θ)v) = ω(v)`, and `Re ω`, `Im ω` are fixed: S43's Weil classes at `E_i⁴`.
- `(p, q) = (3, 1)`: the determinant is `e^{2iθ}`. At `θ = π/2` it is `−1`, and `ω` changes sign: not Hodge (the
  Weil-type fourfold of 5(a)).

**Motif and four curves.** At `P = 1` (the CM point) S43 wrote the Weil class out in four-curve classes. Here the
circle-invariance is carried along the whole conjugacy class by `det_conj`: the determinant does not see `P`.

## Stage 0(b): sources (26 Nov 2026)

A source-check agent read and graded the eleven items of the brief. The full graded record, one section per item, is
`docs/S47-SOURCES.md`. Most of it was read in the papers themselves (`[source, P]`). The exceptions, graded `[source, S]`
or "not found", are: Swinnerton-Dyer (LNM 350), Ikeda 2001, Kohnen 2002, Dummit–Kisilevsky–McKay, Silverman and
Birkenhake–Lange. Theorem numbers for Silverman and Birkenhake–Lange are unconfirmed.

**Confirmed.**
- **Low dimension** (Moonen–Zarhin, Math. Ann. 315 (1999), `[P]`):
  - `g ≤ 3`: every power has its Hodge ring generated by divisors.
  - `g = 4`: on `X` the exceptional classes are Weil classes.
  - `g = 5`: simple fivefolds have none (Tankeev); non-simple ones need pull-backs of Weil classes.
- **Markman** (`[P]`):
  - arXiv:2502.03415, Thm 1.5.1: for every imaginary quadratic `K`, Weil classes on sixfolds of discriminant −1 are
    algebraic. Cor. 1.6.1: the Hodge conjecture holds for abelian fourfolds.
  - The ICM survey arXiv:2509.23403, Cor. 1.3: dimension `≤ 5`.
- **Fermat** (`[P]`): arXiv:2609.27301 (Miranda–Movasati–Rufino–Villaflor) exists.
  - Thm 1.1: the Hodge conjecture holds for all Fermat varieties of degree `< 65` except 44, 51, 52.
  - `X^6_{44}` is the smallest open case in degree and dimension (Remark 4.15).
- **11a1** (LMFDB 11.a2, `[P]`):
  - `Δ_min = −11⁵`, torsion `ℤ/5`, split `I₅`, `c₁₁ = 5`;
  - `L(E,1)/Ω = 0.2 = 1·5/5²`, analytic Sha 1.
- **The Schottky form** (`[P]`):
  - Cléry–van der Geer (arXiv:1409.7176v4) state that `J` is the Ikeda lift of `Δ`.
  - Their §6 table (normalised `J = 1` at `D₄/2`) is `40, −12, 6, 2, −1, 1` at `4A₁, 2A₁⊕A₂, 2A₂, A₁⊕A₃, A₄, D₄`, and
    the agent reproduced it by counting root tuples.
  - The raw `θ_{E₈⊕E₈} − θ_{D₁₆⁺}` is `+5160960` at `D₄/2`: S46's `a_J ∈ 5160960ℤ`.
- **Dimensions** (Poor–Yuen 1996, Thm 2.6, `[P]`): `dim S₈(Γ₄) = 1`. `S₈(Γ₃) = S₈(Γ₂) = 0` is `[S]`.
- **The exceptional primes of `Δ`** (Serre, Bourbaki exp. 416, §3.3, `[P]`): 2, 3, 5, 7, 23, 691.

**Corrections** (each changes something we had written or planned).
1. **Lefschetz group.** "Generated by divisors iff `Hdg = L`" is a statement about all powers `Aⁿ`, and with Murty's
   connected `L` it also needs "no type III factor". Stage 5(a)'s definitions now say this, and ledger L3 records the
   Mumford fourfold.
2. **Discriminant convention.**
   - Markman's discriminant is `det H` in `ℚ^×/Nm K^×`. For a `2n`-fold the split class is `(−1)ⁿ`, so "−1" for sixfolds
     means split. Other authors normalise by `(−1)ⁿ`, so that split = 1.
   - This settles the S43 open item on the convention.
   - Stage 8's candidate `H = diag(1, 1, 3, −1, −1, −1)` (`det −3`, and 3 is not a norm from `ℚ(i)`) is **non-split**.
     It is open in the refereed literature (Mostaed, arXiv:2603.20268) and *claimed* in an unrefereed, primarily
     AI-generated Hexagon item (2610.00477, 22 Oct 2026), which we cite only as a claim.
3. **The `τ` congruences (for stage 1; they supersede the brief's lines on mod 25 and mod 27).**
   - `τ ≡ nσ₉` mod 25 and `τ ≡ n²σ₇` mod 27 hold for **all** `n`. The conditions `5 ∤ n`, `3 ∤ n` belong to the mod 125 and
     mod 81 refinements.
   - Mod `2¹¹` for `n ≡ 1 mod 8` is Kolberg (1962); Ramanujan had mod `2⁸` for odd `n`.
   - The 1916 paper has identities that imply the 691 congruence but never states it. Ramanujan's unpublished manuscript
     states it (Berndt–Ono, eq. (12.7)), and Wilton (1929) is the first printed proof.
   - The `x³ − x − 1` form of the mod-23 rule is Serre's (1967/68, §3.4(b)).
4. **Ribet 1976.** The theorem is right (`p | B_k ⇔ C(χ^{1−k}) ≠ 0`), but the proof uses weight-2 forms on `Γ₁(p)`. The
   `τ` mod 691 congruence is the motivating level-1 case, not the proof.
5. **Eta products.** `η(z)^a η(Nz)^a` with `(N + 1) | 24` has weight **`a = 24/(N + 1)`**.
   - All seven are newforms: 1.12.a.a, 2.8.a.a, 3.6.a.a, 5.4.a.a, 7.3.b.a, 11.2.a.a, 23.1.b.a.
   - `N = 7` and `N = 23` carry the quadratic characters of conductor 7 and 23.
6. **Katsurada–Mizumoto** (for stage 9).
   - Their Thm 3.1 concerns Klingen–Eisenstein series of lower-degree cusp forms, and is vacuous for `J` (no weight-8
     cusp forms in degree 1–3).
   - Only their Remark 4.9 points at the case: the Ikeda lift of `Δ ≡ E₁₂ mod 691`, with `691 | ζ(−11)`.
   - No source states `J ≡ E₈^{(4)} mod 691`.
   - S46 stage 8's asserted weights give the coefficient form at once (`[hand]` from `[script]`): from the
     Siegel–Weil weights `286/691` (`E₈ ⊕ E₈`) and `405/691` (`D₁₆⁺`),
     `691·E₈^{(4)} = 691·θ_{E₈⊕E₈} − 405(θ_{E₈⊕E₈} − θ_{D₁₆⁺}) ≡ −405(θ_{E₈⊕E₈} − θ_{D₁₆⁺}) mod 691`, a non-zero
     multiple of `J` since `691 ∤ 5160960`. This is the degree-4 analogue of `691·E₁₂ ≡ 65520·Δ mod 691`. Stage 9
     compares it with Remark 4.9's eigenvalue form.
