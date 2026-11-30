# The central object: a null cone, a linear form, and their local factors

30 November 2026. This note follows the review (`docs/REVIEW-2026-11-30.md`) and the owner's request for
consolidation: one central object and one geometric picture under the strands of the tree. The strands
covered are:
- the Siegel Eisenstein series and its coefficients;
- eta quotients and Ramanujan's `τ`;
- the packaged zeta functions;
- the Hodge structures of `E × E`;
- elliptic curves and BSD.

Grades:
- **[L]** in Lean;
- **[S]** script-checked;
- **[C]** conjecture.

Classical results are credited, and where we reach one, the link that reached it is named.

## 1. The object

> **A quadratic lattice, its null cone, and a linear form that looks at it**, counted modulo `p^K`. The
> counts, prime by prime, are local factors. Local factors live in one algebra: power series with
> constant term `1`, which are the big Witt vectors.

There are two layers, each with a Lean hub:

| layer | hub | what it says |
|---|---|---|
| geometry | `Hub/NullCone.lean`, `Hub/FrobeniusPencil.lean` | Lagrangians, rank-one forms and the four curves are null vectors; a Siegel index is a linear form on them |
| bookkeeping | `Hub/LocalFactors.lean` | every local factor proved in the tree is a Witt vector, mostly a short sum of Teichmüller vectors `[a] = 1 − aX` |

## 2. The geometric layer

| strand | lattice | null vectors | linear form |
|---|---|---|---|
| Siegel Eisenstein, genus two (S41, S62) | `ω^⊥ ⊂ Λ²ℤ⁴`, signature `(3, 2)` | Lagrangian planes [L] | `det(CZ + D)` |
| Fourier coefficient (S65) | `(b, c, x)` with `bc − x²` | rank-one forms `(s², r², rs)` [L] | the index `T` |
| Hodge on `E × E` (S43, S51) | `NS(E × E)`, signature `(1, 3)` | `E × 0`, `0 × E`, `Δ`, `Γ_α` [L] | intersection with them |
| elliptic curves over `𝔽_q` (TauCeti) | the Frobenius pencil `rπ − s` | | the degree |
| the lattice `ℤ⁴` | the spinor of `ω^⊥` (`Sp(4) ≅ Spin(3, 2)`) [L] | | |

The links that make it one picture:

**G1. The four curves of `α` have the discriminant of the Siegel index `(1, tr α, N α)`** [L,
`det_gram_four`, `det_gram_four_eq_discT`]. The Gram determinant of `E × 0`, `0 × E`, `Δ`, `Γ_α` is
`t² − 4n`, the discriminant of `X² − tX + n`.
- It is `−4` at `α = i` and `−3` at `α = ρ`.
- At the Frobenius `−1 + 2i` of `y² = x³ − x` over `𝔽₅` it is `−16 = a₅² − 4·5` (`det_gram_frob5`).
- The degree form on `Hom` is positive (Hodge index, S51 `degree_pos`). Evaluated at `t − 2α` it gives
  `t² < 4n` (`trace_sq_lt`). That is Hasse's bound, by Weil's argument, in our coordinates.

**G2. On the Frobenius pencil, the degree is the Siegel index on the Veronese null cone** [L,
`degree_frobPencil_eq_linT`, built on TauCeti]:
- `deg(rπ − s) = ℓ_{T_E}(s², r², rs)` with `T_E = (q, −a_q, 1)`, and `(s², r², rs)` is a null vector
  of `bc − x²`.
- TauCeti's Hasse bound becomes `Δ(T_E) ≤ 0` (`discT_frobIndex_nonpos`): the Frobenius pencil of
  every elliptic curve over a finite field is a positive semi-definite Siegel index.

**G3. Cohen's function at `k = 2` counts the curves of the pencil** [S, V3–V5 of
`scripts/numerics/frobenius_pencil_volcano.py`; the local factor `cohen_G` is L].
- The genus-two coefficient at `T = (1, a, p)` is proportional to `H(k − 1, 4p − a²)`.
- At `k = 2`, `H(4p − a²)` is computed from our Cohen factor `σ₁(p^b) − χσ₁(p^{b−1})`. The number of
  `(a, b)` with `y² = x³ + ax + b` of trace `a` is `(p − 1)/2·H(4p − a²)` (Deuring 1941; 101 cases at
  `p ≤ 23`). Summed over `a` it gives `2p` (Kronecker–Hurwitz).
- Garrett's restriction at `(n, m) = (1, p)`, summed over `r`, is therefore a sum over all elliptic
  curves over `𝔽_p` by trace. That is the shape of the Eichler–Selberg trace formula.

**G4. The root count is the volcano** [S, V1–V2].
- For `p ∤ n`, S65's `N_T(p^K) = #{t mod p^K : nt² + rt + m ≡ 0}` is the number of cyclic
  `p^K`-isogenies out of `E_T` (`τ` a root of `T`) whose kernel is stable under `End(E_T)`. Those are
  the isogenies that do not descend the `p`-isogeny volcano (156 cases).
- At index `p` the volcano has the expected shape (52 cases):
  - surface: `1 + χ` horizontal, `p − χ` down;
  - depth `b > 0`: one up, `p` down.
- So the local factor `L_p(T, X) = (1 − X)(1 − pX)Σ_K N_T(p^K)(pX)^K` (`plSum_rootCount`, L) is a
  generating function for the non-descending walks out of `E_T`.
- Kaufhold's `β` is the depth of `E_T` in the volcano, and his recursion `G_{b+1} = 1 − χpX + p³X²G_b`
  climbs it one level at a time.
- *Terminology.* A volcano is a graph, not an algebraic structure. Its vertices are curves with CM by
  orders of a fixed field, its edges are `p`-isogenies, and its levels are the `p`-part of the
  conductor. It has a cycle (the crater) on the top level, with trees below where each vertex has `p`
  children (Kohel 1996). The correspondence "`O`-stable sublattice ↔ root of the norm form" is
  Dedekind's correspondence between primitive ideals and roots. The volcano is the modern name for the
  picture.

**G5. Hasse in genus `g` is a Siegel index of degree `2g`** [S, `scripts/numerics/higher_frobenius_pencil.py`; C
for the count].
- For a curve of genus `g` over `𝔽_q`, put `T_C = ½[Tr(π^i (q/π)^j)]_{i, j < 2g}`, with `q/π` the
  Rosati dual. It is a half-integral `2g × 2g` matrix, computed from the zeta function alone.
- `g = 1` gives `T_E = (1, a, q)`.
- For genus two (24 curves, `p ≤ 13`), `T_C ≥ 0` and `det 2T_C = |disc P_C|`.
- Polynomials with roots off `|α| = √q` give indefinite `T_C`. So the Riemann hypothesis for `C` reads:
  **the higher Frobenius pencil is a Siegel index**. This is Weil's positivity of the Rosati form
  (1948), placed in Siegel's coordinates.
- **Question [C]:** is the degree-`2g` Siegel Eisenstein coefficient at `T_C` a count of curves, or of
  principally polarised abelian varieties, over `𝔽_q` with characteristic polynomial `P_C`? This
  would extend Deuring's count (G3) to higher genus. The class numbers would be those of CM orders of
  degree `2g`. At `g = 2` the index has degree 4, the degree of the Schottky form.

## 3. The bookkeeping layer: local factors are Witt vectors

`Hub/LocalFactors.lean` [L] places every local factor of the tree in the big Witt ring
(`E([a]) = 1 − aX`, Witt sum = product of factors):

| strand | Witt vector |
|---|---|
| Hecke eigenform, Satake `α, β` | `[α] + [β]` |
| `τ` mod 691 | `[1] + [p^{11}]` |
| level 11 mod 5 | `[1] + [p]` |
| Siegel genus two, good `p` | `[1] + [−χp]` |
| Siegel genus two, every `T`, odd `p` | `E([χp])·L = E([1] + [p] + [−p])·F` (Kaufhold) |
| Siegel degree `2k + 1`, `2k + 2`, good `p` | `[1] + Σ([pⁱ] + [−pⁱ])`, and `+ [−εp^{k+1}]` |

**G6. Two towers, two algebras** [L].
- **Genus tower.** Adding a hyperbolic plane is affine on the Witt ring: `w ↦ [1] + [−p] + [p]·w`
  (`hyperbolic_witt`).
- **Conductor tower.** Descending the volcano is affine on the Cauchy algebra:
  `G ↦ 1 − χpX + p³X²G` (`kaufG`).

In both cases each step is one index-`p` move.

## 4. The simple configuration

In genus one everything above is **a line meeting a conic**:
- the conic is the rank-one forms `bc = x²`, the null cone of the Fourier space;
- the line is a Siegel index `T`, which is the norm form of an order `ℤ[α]`;
- over `𝔽_p` they meet in `1 + χ(Δ)` points (`line_meets_conic`, L): secant, tangent or missing;
- over `ℤ/p^K` the meeting points are the non-descending isogenies (G4), and the depth of the tangency
  is the conductor;
- on the four curves of `α` the same discriminant is the Gram determinant (G1);
- for the Frobenius of a curve over `𝔽_q`, Hasse's bound says the line does not cut the conic over
  `ℝ` (G2).

In genus two the conic becomes the Lagrangian quadric in `ℙ⁴`, with `ℤ⁴` its spinor. In genus `g` the
line becomes a `2g × 2g` index, and Weil's theorem says it is positive (G5).

## 5. Open threads

- **[C, G5]** The degree-`2g` coefficient at `T_C` as a count over `𝔽_q`. Test at `g = 2` against
  counts of genus-two curves by `P_C` and Katsurada's factors at good primes.
- **[L target, G4]** `N_T(p^K)` equals the number of `End`-stable cyclic subgroups of order `p^K`, in
  Lean, through TauCeti's `cyclicIsogenyPolynomial` (primitive matrices of determinant `p^K`).
- **[L target, G3]** The count of curves by trace (Deuring), via TauCeti's point counts, against our
  `cohen_G` at `k' = 0`.
- **[L target, G5]** `T_C ≥ 0` from TauCeti's degree form in genus one (done as G2), then Rosati in
  genus two when the library has it.
- Toy models: `docs/PHYSICS-LINKS.md` A25–A27 (singletons, Talbot revivals, `su(3)` level one).

Credits:
- Hasse (1933) and Weil (1948) for the bound and its proof by positivity;
- Deuring (1941) and Kronecker–Hurwitz for the counts;
- Kohel (1996) for volcanoes, and Dedekind for ideals and roots;
- Kaufhold (1959), Cohen (1975) and Katsurada (1999) for the Siegel factors;
- Witt (1937) and Cartier for the Witt model;
- Shioda–Mitani (1974) for binary forms as transcendental lattices;
- TauCeti for the degree form and the Hasse bound in Lean.

No novelty is claimed. The links named G1–G6 are the routes by which our constructions reach these
results.
