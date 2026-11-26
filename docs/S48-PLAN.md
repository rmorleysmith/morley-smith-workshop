# S48 plan: Hodge and BSD in tandem, by building cycles explicitly (26 Nov 2026)

A proposal for the owner, after S47. The owner's direction (26 Nov 2026, evening): progress the Hodge conjecture and
the Birch–Swinnerton-Dyer conjecture in tandem; the key theme is to create and show algebraic cycles explicitly; turn
speculation and numerical tests into theorems one at a time; where a construction is stuck, state the objects and
how they interact. Nothing here is agreed staging. Nothing here claims novelty or progress on either conjecture.

**Grades** as in `docs/S47-PROGRESS.md`: `[Lean]`, `[script]`, `[source, P]` (the paper's own text read),
`[source, S]`, `[memory]` (not yet checked), `[hand]` (computed here, to be asserted), `[speculation]`. For Markman's
papers, `[P]` items were read in S47 stage 0(b) (`docs/S47-SOURCES.md`, item 2) or re-read on 26 Nov from the arXiv
pages; "summary" marks a point taken from a machine summary of the later sections, to be re-read.

**Regraded in S48 stage 0(b)** (`docs/S48-SOURCES.md`, §6): the grades below are the regraded ones, and two
passages were corrected, §2.4 (the range of `d`) and CS1 (Schoen's method).

## 1. Why the two conjectures belong together

Both say that an invariant computed by linear algebra and analysis is accounted for by algebraic cycles.

| | Hodge | Birch–Swinnerton-Dyer |
|---|---|---|
| Cohomology | `H^{2p}(X)`, even degree | `H¹(E)`, odd degree |
| The cycles | subvarieties of codimension `p`, up to homological equivalence | rational points: zero-cycles of degree 0 on `E`, up to rational equivalence |
| How a cycle is detected | its class, a map of Hodge structures `ℤ(−p) → H^{2p}` | its Abel–Jacobi image, an **extension** of `ℤ` by `H₁(E)` |
| The analytic side | pole order of `L(H^{2p}, s)` (Tate; S41's counts 109, 212, 404) | zero order of `L(E, s)` at `s = 1` |
| Proved where | someone built the cycles: divisors (theta functions); abelian varieties of dimension `≤ 5` (Markman) | someone built the points: analytic rank `≤ 1` (Heegner points; Gross–Zagier, Kolyvagin) |
| The wall | exceptional classes off CM points; the variational conjecture | rank `≥ 2`: no construction of points |

- A Hodge class is a *homomorphism* from the unit object; a rational point is an *extension class* of it. The
  Beilinson–Bloch conjecture states both at once: the order of `L(H^{2p−1}(X), s)` at `s = p` is the rank of the
  homologically trivial cycles of codimension `p` (`[memory]`). BSD is the case `X = E`, `p = 1`.
- In both proved regions the cycles come from **special points plus a transport mechanism**:
  - Heegner points: a CM point of the modular curve, carried to `E` by the modular parametrisation (an Abel–Jacobi
    map);
  - Markman: a sheaf built from the Abel–Jacobi curve in a Jacobian, carried by Orlov's equivalence and then across a
    family by a deformation theorem (§2).
- What the corpus already has on each side:
  - **Hodge side** (S43–S47): linear cycles and their walls (`docs/S47-LIMITS.md`).
  - **BSD side** (S35–S36, `[Lean]`): for `f = η(z)²η(11z)²` and the curve 11a1,
    - `a(n) ≡ σ*(n) (mod 5)`; `(5, 5)` has order 5 over every field with `11 ≠ 0` (`ElevenFive/`);
    - Manin's argument `5L(f, 1) =` a period; the cusp `0` has order exactly 5 in `ℂ/Λ_f`;
      `Λ_f = ℤ·5I₀ + ℤ·w` is a lattice (`Manin/Level11*.lean`);
    - Birch's identity and integrality of the quadratic twists' central values; the Riemann bilinear relations and
      `⟨f, f⟩`; Eichler–Shimura at level 11.
  - **TauCeti** (pin `522d48f`, scanned 26 Nov): the BSD statement (`BirchSwinnertonDyer/Statement.lean`); 11a1 and
    37a1 as worked examples, with `(0, 0)` of infinite order on 37a1 by reduction at two primes; Tate's algorithm
    (type `I₅` at 11); Selmer groups, canonical heights, regulators, real periods; modular symbols; Mazur's
    `cuspidalIndex`; a large Clifford and Spin library; mixed Hodge structures.
  - **Not found** in TauCeti: Heegner points, Gross–Zagier, the modular parametrisation as a map to the curve, the
    complex uniformisation `ℂ/Λ ≅ E(ℂ)`, half-integral weight forms, Fourier–Mukai transforms, extensions of mixed
    Hodge structures.

## 2. Markman's work: a rundown

### 2.1 What is proved

- **Weil's question (1977).** An abelian variety of dimension `2n` with an action of an imaginary quadratic field `K`
  of signature `(n, n)` carries two exceptional Hodge classes in `H^{2n}`, the Weil classes (S43, S47 stage 5). Are
  they algebraic?
- **2018 (J. Eur. Math. Soc. 25 (2023), arXiv:1805.11574)** `[P]`: yes for the generic abelian fourfold of Weil type,
  every `K`, discriminant 1. The route goes through hyperkähler varieties of generalised Kummer type, whose third
  intermediate Jacobians are such fourfolds (an observation of O'Grady).
- **2025 (arXiv:2502.03415, Thm 1.5.1)** `[P]`: yes for abelian **sixfolds** of Weil type of discriminant `−1` (the
  split case), every `K`.
  - Schoen's degeneration (a split sixfold degenerates to a fourfold of any discriminant times a surface) then gives
    all fourfolds of Weil type.
  - With Moonen–Zarhin and Ramón Marí: **the Hodge conjecture for all abelian fourfolds** (Cor. 1.6.1).
  - With Tankeev and Moonen–Zarhin: dimension `≤ 5` (ICM survey arXiv:2509.23403, Cor. 1.3).

### 2.2 The objects

- `X`, an abelian variety of dimension `n`; `X̂`, its dual. The variety of Weil type will be `X × X̂`, of dimension `2n`.
- `V = H¹(X, ℤ) ⊕ H¹(X̂, ℤ)`, of rank `4n`, with the pairing `((w₁, t₁), (w₂, t₂)) = t₁(w₂) + t₂(w₁)`. It is a sum of
  `2n` hyperbolic planes `[P]`.
- The spin group `Spin(V)` acts on `H*(X, ℤ)`. The even cohomology `S⁺` and the odd cohomology `S⁻` are its half-spin
  representations `[P]`. (The action is by wedging with classes of `H¹(X)` and contracting with classes of `H¹(X̂)`.)
- A **pure spinor** is a spinor killed by a maximal isotropic subspace `W` of `V`; such spinors form a line `ℓ_W`,
  and `W ↦ ℓ_W` embeds the isotropic Grassmannian in `ℙ(S^±)` `[P]`. Examples: `1 ∈ H⁰` (for `W = H¹(X̂)`), the point
  class (for `W = H¹(X)`), and `exp(√−d·Θ)` `[P]`.
- A **`K`-secant sheaf** is a coherent sheaf `F` on `X` whose Chern character lies in a plane `P ⊂ H^{ev}(X, ℚ)` spanned
  by Hodge classes, such that the line `ℙ(P)` meets the spinor variety in two complex-conjugate points defined over
  `K` `[P]`.
- **Orlov's equivalence** `Φ : D^b(X × X) → D^b(X × X̂)`. On cohomology it is the classical isomorphism of
  `Spin(V)`-representations (spinors ⊗ spinors ≅ exterior algebra of `V`), and `H*(X × X̂) = Λ*V` `[P]`.

### 2.3 The construction, in five steps

1. **A `K`-structure from two spinors.** Two conjugate pure spinors `ℓ, ℓ̄` over `K` give an embedding of `K` into the
   endomorphisms of `X × X̂`, making it of Weil type, and a family of deformations of dimension `n²` that keeps the
   `K`-action (9-dimensional for `n = 3`) `[P]`.
2. **A cycle at the special point.** A sheaf `F` on `X` with `ch(F)` on the secant line through `ℓ, ℓ̄`. For `n = 3`,
   `X` is the Jacobian of a genus-3 curve `C`, and `F` is built from the ideal sheaf of several translates of the
   Abel–Jacobi curve `C ⊂ X` `[P]`.
3. **Transport.** `E = Φ(F₁ ⊠ F₂)` is an object on `X × X̂`. Its Chern character lies in the image of `P ⊗ P`, and that
   image contains the Weil classes `[P]`. (Mechanism, `[P]`, Prop. 1.2.1: the image of `ℓ ⊗ τ(ℓ)` projects to the top
   exterior power `∧^{2n}W` of the isotropic subspace of `ℓ`, which is the `K`-determinant. The class that stays
   Hodge is `κ(E) = exp(−c₁(E)/r)·ch(E)`.)
4. **Deformation.** If `E` deforms with `X × X̂` along the Weil-type family, its characteristic classes are algebraic
   on every member `[P]`. The tool is the **semiregularity theorem** (Buchweitz–Flenner): a semiregular sheaf deforms
   wherever its Chern character stays of Hodge type. This is a proved case of the variational Hodge conjecture.
5. **The hard part** is proving semiregularity: "the proof of their semiregularity is special to genus 3" `[P]`. An
   equivariant version, with cyclic groups of order `d + 1`, is what is actually used `[P]`.

### 2.4 The secant sheaf, computed in our terms `[hand]`

Take `K = ℚ(√−d)`, `X` a principally polarised threefold with theta class `Θ`, and the pure spinors
`ℓ = exp(√−d·Θ)`, `ℓ̄ = exp(−√−d·Θ)`. The secant plane is `P = ⟨1 − (d/2)Θ², Θ − (d/6)Θ³⟩`.
- On a Jacobian of genus 3: `[C] = Θ²/2` (Poincaré), `[pt] = Θ³/6`, and `ch(𝒪_C) = [C] + (1 − g)[pt]`.
- For `m` disjoint translates twisted by `kΘ`:
  `ch(I(kΘ)) = 1 + kΘ + ((k² − m)/2)Θ² + (k³/6 − km/2 + m/3)Θ³`.
- This lies in `P` exactly when `m = k² + d` and `(k − 1)(k² + d) = 0`: so **`k = 1` and `m = d + 1`**.
- **Confirmed by the source** `[P]`: Markman's sheaf is `F₁ = I_{∪C_i}(Θ)` with `d + 1` generic translates, on
  `X = Pic²(C)`, `C` non-hyperelliptic of genus 3; his `q` in the survey is this `d`.
- **Correction.** The arithmetic allows `d = 1` (two translates, `ch = cos Θ + sin Θ`), but his §1.4 requires
  `d ≥ 3`. For `K = ℚ(i) = ℚ(√−4)` take `d = 4`: **five translates**, with `ch = cos 2Θ + ½ sin 2Θ`.

Asserted in stage 3(a) (`scripts/numerics/secant_sheaf.py`), which also finds: for `n = 2` the ideal sheaf of `d`
points has `ch = α`; in genus `≥ 4` curve-ideal sheaves are never secant.

### 2.5 Where it meets our walls, and what we take from it

| Markman's step | Our wall (`S47-LIMITS.md`) | Reachable in our framework? |
|---|---|---|
| 1, 3: spinors, `S ⊗ S ≅ Λ*V` | none: linear algebra in `Λ*` | yes (track D) |
| 2: the Abel–Jacobi curve | W1, non-linear cycles | its class, yes (track B); the curve itself is an input |
| 4, 5: semiregular deformation | W3, families | no: a named input |
| discriminant `(−1)ⁿ` (`H¹(X)` is a Lagrangian in `V`, `[hand]`) | W5 | the arithmetic, yes (`Discriminant.lean`) |

- **Is it paramount?** As a template, yes: it is the only method that carries a cycle off a special point across a
  whole family of Weil type. Its linear algebra can be formalised and tested in our coordinates. Its deformation step
  should be cited, not reproved.
- At `n = 1` (`X = E_i`, `X × X̂ = E_i × E_i`) the machine should return our four curves: Orlov's kernel is the Poincaré
  bundle, whose class is `[Δ] − [E × 0] − [0 × E]`, S47's `reducedClass` at `φ = 1` (`[hand]`, stage D3).
  - **After stage 6(a)** (`[script]`): it returns three of them. The Weil classes are `[E × pt] − d[pt × E]` and
    `[Δ] − [E × pt] − [pt × E]`; `Γ_i` is not a Weil class of this action. In general they are the real and imaginary
    parts of `(B − dA + √−d·π)ⁿ/n!`.

## 3. A first explicit cycle, already in hand

`[script]`, `scripts/numerics/heegner_points_11a.py` (mpmath, 70 digits; the last check exact).

Our level-11 Abel–Jacobi map `φ(τ) = 2πi∫_{i∞}^{τ} f = Σ (a_n/n)qⁿ` (S36(d)) takes values in `ℂ/Λ_f`. With the
uniformisation `x = ℘(z) + 1/3`, `y = (℘′(z) − 1)/2`:
- the periods of seven elements of `Γ₀(11)` lie in `ℤΩ + ℤω₂`, `Ω = 5L(f, 1) = 1.2692093…`, `ω₂ = Ω/2 + 1.4588166…i`;
- `z = Ω/5` gives the torsion point `(16, −61) = 2·(5, 5)` of S35(b);
- at the CM points `τ = (−b + √D)/22` (class number 1, `11` split) it gives **Heegner points**:

| `D` | `τ` | the point of 11a1 |
|---|---|---|
| `−7` | `(−9 + √−7)/22` | `((1 − √−7)/2, −2 − 2√−7)` |
| `−8` | `(−6 + √−8)/22` | `(−3 + √−2, 3 + 3√−2)` |
| `−19` | `(−5 + √−19)/22` | `(−7 + 2√−19, 37 + 2√−19)` |

- Each point satisfies `y² + y = x³ − x² − 10x − 20` **exactly** (integer arithmetic in `ℤ[√D]`).
- `2 Re z` is a multiple of `Ω/5`: the trace to `ℚ` is torsion, as it must be (11a1 has rank 0).
- Expected and not yet shown: each has infinite order (it gives a rational point on the quadratic twist by `D`).

These are algebraic cycles made explicitly from CM points of our orbifold, by our own form. On the BSD side they play
the part the four curves play on the Hodge side.

## 4. The plan: four tracks

Sizes: S (one sitting), M (a few), L (many). Each stage names what it has now and what it should become.

### Track A. Cycles from CM points

| Stage | Statement | Now → target | Ingredients |
|---|---|---|---|
| A1 (BSD) | The three points of §3 lie on 11a1 and have infinite order | `[script]` → `[Lean]` | Mathlib's group law; TauCeti's reduction certificate (`not_isOfFinAddOrder_of_coprime`, used for 37a1). The link "`= φ(τ_D)`" stays `[script]` until `ℂ/Λ_f ≅ E(ℂ)` exists. S–M |
| A2 (BSD) | Gross–Zagier numerically: the height of `P_D` against `L′(E/K, 1)`, with our `⟨f, f⟩` (`[Lean]`, S36(c)). On 37a1: Heegner points as multiples `b(D)·(0, 0)`, with `b(D)` the coefficients of a weight-3/2 form (Gross–Kohnen–Zagier) | new → `[script]` | Sources to read and grade: Gross–Zagier 1986, Gross–Kohnen–Zagier 1987, Zagier 1984 (`[memory]`). M |
| A3 (Hodge) | Hecke correspondences on `E_i × E_i`: `T_n = Σ_{deg φ = n} Γ_φ` has class `r₂(n)([E × 0] + n[0 × E])` (the cross terms `D_φ` cancel in pairs `±φ`) and `Δ · T_n = (n + 1)r₂(n)`; the generating series of the classes is `θ_{ℤ[i]}` and its derivative | `[hand]` → `[Lean]` | `endoGraph`, `reducedClass` (`Intersections.lean`). S |
| A4 (both) | Statement only: generalised Heegner cycles are graphs of isogenies inside a Kuga–Sato variety times `E^r` (Bertolini–Darmon–Prasanna); for `Δ`, Heegner cycles of weight 12 (Zhang) | `[memory]` → `[source]` | Reading. The object in which a Heegner point and a graph class are the same thing |
| A5 (BSD) | **Added 26 Nov 2026 on the owner's word.** Geodesic periods on `X₀(11)`, the real-quadratic twin of A1: for `D > 0` with 11 split, the period of the closed geodesic of `[11, b, c]` is an integer vector of `Λ_f`, and the class sum satisfies `P_D² = √D·L(f, 1)·L(f ⊗ χ_D, 1)` | `[script]` probe → `[script]` recorded → `[Lean]` for one period | `scripts/numerics/geodesic_periods_11a.py`; `period11` (S36). S |

A2 is the rank-one twin of S47 stage 9(b): there the coefficients of a half-integral weight form were the Fourier
coefficients of `J`; here they are multiples of a rational point.

### Track B. Curves in their Jacobians (the first non-linear cycles)

| Stage | Statement | Now → target | Ingredients |
|---|---|---|---|
| B1 (Hodge) | For every `Z ∈ ℍ_g`, the class `γ = Σ a_k ∧ b_k` is Hodge on `ℂ^g/(ℤ^g + Zℤ^g)`. It is the class of the Abel–Jacobi curve when `Z` is a period matrix (Poincaré, named input). With `curve_closure`: all `γ^d/d!` are algebraic on Jacobians | `[Lean]` on `E_i^g` only → `[Lean]` for every `Z` | `stdForm_circle` (`Divisors.lean`), `siegelACS Z` (`Siegel/Hodge.lean`), `IntegralWall.lean`. S–M |
| B2 (BSD) | On `X₀(11)`: the function `(η(z)/η(11z))¹²` has divisor `5(0) − 5(∞)`, an explicit rational equivalence; the cusp class is the torsion point | `[script]` (Ogg, S47 stage 7) → `[Lean]` for the `q`-expansion statement | `LevelEleven`, `Manin/Level11Order.lean`. S |
| B3 (both) | Genus 2: `X₀(23)` inside `J₀(23)`. The curve is the theta divisor of its Jacobian; real multiplication by `ℚ(√5)` gives Néron–Severi rank 2; the cusp class has order 11 | `[script]` for the period matrix (S36(e)) → `[script]` exact for the lattice and Hecke action | `Manin/LevelN.lean`, `level23_siegel.py`. M–L |

### Track C. Extension classes (the common language)

| Stage | Statement | Now → target | Ingredients |
|---|---|---|---|
| C1 | A point `z` of `E = ℂ/Λ` is a mixed Hodge structure on `ℤ ⊕ Λ` (weights 0 and −1); two such are isomorphic as extensions iff `z − z′ ∈ Λ`. So `Ext¹(ℤ, H₁(E)) = E(ℂ)` | `[memory]` (Carlson) → `[Lean]` | TauCeti `Geometry/Hodge/Mixed/`. M |
| C2 | The Tate parameter `q` is the extension class of the limit at the cusp (`ℤ` by `ℤ(1)`, class in `ℂ^×`); stage 6's `N : Gr₂ ≅ Gr₀` is its logarithm | `[hand]` → `[Lean]` | `Degenerations.lean`, TauCeti `TateCurve/`. M |
| C3 | Statement only: Selmer groups as the `ℓ`-adic version; Ш as extensions that are points locally and not globally | `[memory]` → `[source]` | TauCeti `GaloisCohomology/Selmer/`. Reading |

C2 puts the Tamagawa number (`c_p = v_p(q)`) and a rational point on the same footing: both are extension classes.

### Track D. Markman in our coordinates

| Stage | Statement | Now → target | Ingredients |
|---|---|---|---|
| D0 | Read and grade: the ICM survey (23 pp.), §§1–3 of arXiv:2502.03415, Schoen 1998 Prop. 10; pure spinors (Chevalley) | summary → `[source, P]` | `docs/S47-SOURCES.md` |
| D1 | `Λ*H¹` is a Clifford module for `V = H¹ ⊕ (H¹)*` with the hyperbolic form (wedge and contraction), even and odd parts the half-spin modules | `[memory]` → `[Lean]` | Mathlib `CliffordAlgebra`, `ExteriorAlgebra`; TauCeti `CliffordAlgebra/Contraction`, `Module/`. M |
| D2 | The secant computation of §2.4: `ch(I(kΘ)) ∈ P ⟺ k = 1, m = d + 1`; `cos Θ + sin Θ` for `ℚ(i)` | `[hand]` → `[script]` | exact polynomial identities. S |
| D3 | `n = 1` and `n = 2` in our coordinates: the two pure spinors of the `ℚ(i)`-structure; `ℓ ⊗ ℓ ↦` the Weil class; the Poincaré class `= reducedClass 1`; on `E_i⁴`, the image of `P ⊗ P` in `Λ⁴` against S43's Weil classes | `[memory]` → `[script]` → `[Lean]` | `lefschetz_hodge.py`, `WeilFamily.lean`. M |
| D4 | Semiregularity as a named input; with D3 and `weilClasses_circle_iff`, a conditional Lean statement of the shape of Markman's theorem | statement | S |

## 5. The theorem queue (one at a time)

Each line is a single result to move up one grade. The order is a suggestion.

| # | Result | Now | Target | Size |
|---|---|---|---|---|
| 1 | A1: three Heegner points on 11a1, on the curve and of infinite order | `[script]` | `[Lean]` | S–M |
| 2 | B1: `γ` is Hodge on every principally polarised torus | `[Lean]` on `E_i^g` | `[Lean]`, all `Z` | S–M |
| 3 | D2: the secant sheaf count `m = d + 1` | `[hand]` | `[script]` | S |
| 4 | A3: Hecke correspondences on `E_i × E_i` | `[hand]` | `[Lean]` | S |
| 5 | `η(z)²η(11z)² ≡ Δ (mod 11)`, so `τ(n) ≡ a_n(11a) (mod 11)` (S47 stage 1, open problem) | `[script]` | `[Lean]` (needs Frobenius for power series) | S–M |
| 6 | C1: points as extensions | `[memory]` | `[Lean]` | M |
| 7 | D1, D3: the Clifford module and Markman at `n = 1` | `[memory]` | `[Lean]` | M |
| 8 | Integral classes: `θ^c/c!` primitive, S43's gap 64 (HODGE-STATUS §6, E) | `[script]` | `[Lean]` | M |
| 9 | A2: Gross–Zagier and Gross–Kohnen–Zagier numerically | new | `[script]` | M |
| 10 | BSD for 11a1 as a conditional Lean theorem against TauCeti's statement, with the inputs named: modularity, Manin constant 1, rank 0, Ш trivial | pieces `[Lean]` (S35) | `[Lean]`, conditional | M |
| 11 | B3: `X₀(23) ⊂ J₀(23)`, exact lattice and Hecke action | `[script]`, numerical | `[script]`, exact | M–L |
| 12 | Stage 2's comparison: circle-invariants are the classes of type `(p, p)` in TauCeti's decomposition | `[source, S]` | `[Lean]` | M |

## 6. Construction sheets: where we are stuck, with the objects named

### CS1. A cycle for the Weil class off the CM point (walls W2, W3)

- **Objects.**
  - `K = ℚ(i)`; `V = K⁴`, real dimension 8, lattice `ℤ[i]⁴`; a hermitian form `h` of signature `(2, 2)`.
  - The complex structures `J = PJ₀P⁻¹`, `J₀ = diag(i, i, −i, −i)`: a 4-dimensional family of abelian fourfolds `A_J`.
  - Classes: the polarisation `θ` in degree 2; the Weil classes `Re ω`, `Im ω` in degree 4, `ω = det_K`.
- **How they interact.**
  - On the generic member the Hodge classes of degree 4 are `⟨θ², Re ω, Im ω⟩` (`[script]`), and `ω` is Hodge on every
    member (`weilClasses_circle_iff`, `[Lean]`).
  - `θ²` is a product of divisors everywhere. `ω` is a product of divisors only at special members such as `E_i⁴`, where
    the Néron–Severi rank jumps from 1 to 16 and the factors are graph classes (S43).
  - So a cycle for `ω` on the generic member is a surface that no divisor classes cut out.
- **What cannot work** (`[hand]`, from Milne's Prop. 5.4, `[P]`: direct images of Lefschetz classes under maps of
  abelian varieties are Lefschetz): any cycle made from curves in `A_J` by translation, addition and endomorphisms.
  Its class is a Pontryagin product of curve classes, and curve classes are Lefschetz classes (hard Lefschetz), so the
  result stays in the divisor algebra. S44 saw this as "curve-built classes give `θ` only".
- **What works nearby.**
  - Schoen (`[P]`, van Geemen §7; **corrected**, our first description was wrong): explicit cycles on Prym
    varieties. A genus-3 curve `C₃` with a subgroup of order 3 in its Jacobian has an unramified triple cover
    `C₇ → C₃`; its Prym `P` is a fourfold of Weil type for `ℚ(√−3)`. The canonical plane `|K| ≅ ℙ² ⊂ S⁴C₃` is simply
    connected, so it lifts to **three** copies in a triple cover; pushed to `P`, their classes span the Weil
    classes. For `ℚ(i)`: Pryms of a tower of double covers from a subgroup of order 4.
  - Why this escapes the obstruction above: the three copies together are a pull-back, but each copy alone is a
    *component*, not something made from curves by addition (`[hand]`).
  - Markman: the second-order characteristic class of a sheaf that is not a sum of line bundles (§2).
- **What is missing in our framework.** A source of sheaves or vector bundles on `A_J` that exist for every `J` of the
  family and are not built from line bundles. The spinor side of §2 says what their Chern characters must look like.
- **To read.** Markman's ICM survey (arXiv:2509.23403); van Geemen's introduction to the Hodge conjecture for abelian
  varieties (1994, `[memory]`); Schoen 1988 and 1998.

### CS2. The non-split Weil sixfold `h = diag(1, 1, 3, −1, −1, −1)` (wall W5)

- **Objects.** `K = ℚ(i)`; the sixfold `A` with `det h = −3`, Witt index 2; the split sixfold with `det h = −1`, Witt
  index 3; `P = diag(1, 1, √3, 1, 1, 1)`, which carries one to the other over `ℚ(√3)` only (`frontier_atlas.py`,
  `Discriminant.lean`).
- **How they interact.** Markman's `X × X̂` is always split, because `H¹(X)` is a maximal isotropic subspace of `V`.
  The non-split `A` has no such subspace over `K`: 3 is not a norm from `ℚ(i)`.
- **A sharper form of the wall** (`[hand]`, by analogy with Schoen's Prop. 10, which is `[P]` for sixfolds through
  Markman's quotation; the eightfold analogue is ours).
  - Let `B` be an abelian surface with `K`-action of signature `(1, 1)` and `det h_B = −3`. Then `A × B` has dimension 8
    and `det = 9`, a norm: **`A × B` is a split Weil eightfold.**
  - Such a `B` has quaternionic multiplication by the algebra `(−1, 3)` over `ℚ`, which is ramified at 2 and 3. So `B`
    lies on the **Shimura curve of discriminant 6** (`[hand]`).
  - If the Weil classes of split eightfolds were algebraic, restricting to `A × B` would give the Weil classes of `A`,
    as fourfolds follow from sixfolds.
  - So the open sixfold would follow from Markman's programme at `n = 4`: secant sheaves on abelian fourfolds. For
    dimension `≥ 8` the survey only "express[es] the hope that a speculative stronger version of the
    Semi-regularity theorem" would work `[P]`.
- **What an idea would have to supply.** Either semiregularity for a secant sheaf on an abelian fourfold, or a
  construction that uses the quaternionic surface `B` directly.
- The Hexagon items claiming the `[−3]` case (unrefereed, unread) remain claims.

### CS3. Rank two (the BSD wall)

- **Objects.** A curve of rank 2, for instance 389a1, `y² + y = x³ + x² − 2x`, with independent points `(0, 0)`
  and `(1, 0)` (LMFDB, `[S]`); its form `f` of level 389; `L(E, 1) = L′(E, 1) = 0`.
- **How they interact.** The machine of §3 still runs, but its output is torsion: by Gross–Zagier the height of a
  Heegner point is a multiple of `L′(E/K, 1)`, which vanishes. One CM point gives one extension class; rank 2 needs a
  second, independent one.
- **What is known nearby** (`[memory]`): Kolyvagin's derived classes still carry information (TauCeti has
  `KolyvaginDerivative`); diagonal cycles on triple products (Gross–Kudla–Schoen; Darmon–Rotger) reach some rank-2
  situations `p`-adically.
- **Where it touches the Hodge side.** A pair of points `(P, Q)` is a zero-cycle on `E × E`, the surface of the four
  curves. The regulator is a `2 × 2` determinant of heights, a quantity on `E × E`. Rank 2 is naturally a question
  about cycles on the square (`[speculation]`).

## 7. Suggested order

1. **A1** (BSD): make the three Heegner points Lean theorems.
2. **B1** (Hodge): the class of the Abel–Jacobi curve is Hodge on every principally polarised torus.
3. **D2, then D0–D1** (Markman): the secant count as a script; read the survey; the Clifford module.
4. **A3, C1**: Hecke correspondences; points as extensions.
5. Then the numerics (A2), genus 2 (B3), and the rest of the queue.

Each step alternates sides, so both conjectures advance together. After each one, the queue table in §5 is updated
and the next is chosen.
