# Convex hulls in the corners picture

Written 16 Dec 2026 (probe `probe/convex-hulls`). This document computes the items of `docs/RANK-LADDER.md` §5 that
were marked "to compute", in the setting of `docs/CORNERS-KEY-FACTS.md`. The maximal orders `O_1, …, O_h` of the
quaternion algebra ramified at `p` and `∞` are read from `tau-track/TauTrack/TernarySplit` (trace form `q = 2·nrd`),
at the 13 levels 11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197.

Scripts are in `scripts/numerics/convex_hulls/`, each with its output (`*.out`).

**Tags**

| Tag | Meaning |
|---|---|
| `[script]` | Exact and asserted in a script of this directory. |
| `[computed]` | Computed with PARI in floating point, printed and read, not asserted. |
| `[classical]` | A published theorem, recalled with its source. |
| `[reading]` | An interpretation. |

**Summary**

| §5 item | Result |
|---|---|
| 1. Units | At every class of the 13 levels the units' hull is a segment, square or regular hexagon (`w = 1, 2, 3`). At `p = 2` it is the 24-cell, f-vector `(24, 96, 96, 24)`, with regular octahedral facets. At `p = 3` it is the 6,6-duopyramid, f-vector `(12, 48, 72, 36)`. `[script]` |
| 4. Equilibrium | `e(D)` is mirror-symmetric for every `D` computed, `|D| ≤ 30000` (`[script]`), so the hull lives in the mirror-invariant simplex. At 11 of 13 levels it *is* that simplex, and its vertices are the `D` whose CM points all reduce to one mirror orbit. The distance to the equilibrium decays like `\|D\|^{−1/4}` in mean square (`[computed]`). At `h = 2` the rank-two `D` sit exactly at the equilibrium. |
| 5. Mordell–Weil | Hexagons in rank 2 and truncated octahedra in rank 3: the generic Voronoi types, with no pattern beyond genericity (`[computed]`). Correction: the corpus generators of `11a1 ⊗ χ₋₁₀₀₇` span a sublattice of index 3 (`[script]`). |
| 6. Heegner | For 37a1, `y_D = n_D·P` exactly, with `n_D = −u_D·c(\|D\|)` for the 37a1 eigenform `g` of Kohnen's plus space `S⁺_{3/2}(148)`, at 150 discriminants (`[script]`). Collinearity is automatic in rank one; the coordinates are the content. |
| 3. Newton polygon | At good primes, one slope exactly when the curve is supersingular, which is exactly when `j(E) mod ℓ` is a configuration at level `ℓ` (`[script]`). At its own level the curve has multiplicative reduction, so §5 item 3 is restated below. |

## 1. The units' hull is the corner polygon

`scripts/numerics/convex_hulls/unit_hulls.py` `[script]`.

**At the 13 levels.**
- For each class `O_i`, the units are the vectors of norm 1 (`xᵀSx = 2`), and there are exactly `2w_i` of them.
- In cyclic order `u_0, …, u_{2w−1}`, their Gram matrix is the circulant `(2 cos(π(k − l)/w))`:
  - `[2, −2]` for `w = 1`;
  - `[2, 0, −2, 0]` for `w = 2`;
  - `[2, 1, −1, −2, −1, 1]` for `w = 3`.
- A Gram matrix fixes a configuration up to isometry. So the units are the vertices of a segment, a square or a regular
  hexagon on the circle `nrd = 1`, in a line or a plane (rank 1 or 2).
- The face lattice of the hull, computed exactly in coordinates on the plane, has `2w` vertices and `2w` edges.

| `p` | `h` | segments | squares | hexagons |
|---|---|---|---|---|
| 11 | 2 | 0 | 1 | 1 |
| 17 | 2 | 1 | 0 | 1 |
| 19 | 2 | 1 | 1 | 0 |
| 43 | 4 | 3 | 1 | 0 |
| 53 | 5 | 4 | 0 | 1 |
| 61 | 5 | 5 | 0 | 0 |
| 67 | 6 | 5 | 1 | 0 |
| 73 | 6 | 6 | 0 | 0 |
| 89 | 8 | 7 | 0 | 1 |
| 109 | 9 | 9 | 0 | 0 |
| 113 | 10 | 9 | 0 | 1 |
| 163 | 14 | 13 | 1 | 0 |
| 197 | 17 | 16 | 0 | 1 |

**At `p = 2`: the 24-cell.**
- The Hurwitz order `ℤ⟨1, i, j, (1 + i + j + k)/2⟩` has 24 units, which span `ℝ⁴`.
- The facets are found exactly. For each 4-subset of affinely independent units, the script takes the hyperplane
  through them (integer normal by cofactors) and keeps it when every unit lies on one side.
- The faces are the intersections of facets.
- The f-vector is `(24, 96, 96, 24)`.
  - Every facet is a regular octahedron: six vertices, each at squared distance `s` from four others and `2s` from the
    sixth.
  - Every 2-face is an equilateral triangle.
  - All 96 edges have squared length 2.
- This is Coxeter's `{3, 4, 3}` (Coxeter, *Regular Polytopes*, 1948). `voronoi_configurations.py` calibrates the
  Voronoi cell of the same lattice as a 24-cell with symmetry group of order 1152. `[reading]` The two 24-cells are
  polar to each other, since the Voronoi-relevant vectors of `D₄` are its 24 minimal vectors.

**At `p = 3`: the 6,6-duopyramid.** This level is not in §5's list; it completes the picture.
- The maximal order `ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩`, with `i² = −1` and `j² = −3`, has trace form `A₂ ⊕ A₂`.
- Its 12 units form two regular hexagons in orthogonal planes.
- Their hull is the free sum of the two hexagons, with f-vector `(12, 48, 72, 36)`. Every facet is a tetrahedron,
  spanned by an edge of one hexagon and an edge of the other.

**Reading.** For `p > 3` the units' hull is a polygon in the plane of the CM order `ℤ[i]` or `ℤ[ρ]` that the corner
contains. The trace formula's weights `½` and `⅓` are the reciprocals of the polygons' half-orders. Only at `p = 2, 3`
do the units span four dimensions. `[reading]`

## 2. Gross points in the simplex

`scripts/numerics/convex_hulls/gross_points.py`; output `gross_points.out`, with `|D| ≤ 30000` (about 4500
discriminants per level).

### 2.1 Definitions and method

**The point.**
- `D < 0` is a fundamental discriminant with `p` inert.
- `e(D) = Σ_i m_i(D)[O_i]`, where `m_i(D)` counts the optimal embeddings `O_D → O_i` modulo `O_i^×`. These are the
  orbits of `optimal_embeddings.py`, and Gross's point (Gross 1987, §1).
- The normalised point is `μ_D = e(D)/2h(D)`. It is a probability vector, since `Σ_i m_i(D) = 2h(D)`.

**The equilibrium** is `μ_0 = (1/w_i)/Σ_j(1/w_j)`.

**The norm.**
- Distances use `⟨u, v⟩ = Σ_i u_i v_i w_i`. This is Gross's height pairing on the Brandt module,
  `⟨[O_i], [O_j]⟩ = w_i δ_ij`, and it is the norm dual to `⟨f, g⟩ = Σ f(i)g(i)/w_i` on functions.
- In this norm the cusp eigenvectors are orthogonal to the equilibrium.
- The squared distance `|μ_D − μ_0|²` is computed as an exact rational.

**The amplitude.**
- `t_D = Σ_i m_i(D) ψ(i)`, where `ψ` is the Brandt eigenvector of a curve, viewed as a function on the classes.
- This is Gross's pairing `⟨e(D), v_f⟩`.
- The displacement of `μ_D` along `ψ` is `t_D/(2h(D)·|ψ|)`, with `|ψ|² = Σ ψ(i)²/w_i`.

**Method (exact).**
- For fundamental `D` every embedding is optimal.
- `x ↦ 2x − δ` is a bijection from the embeddings to the vectors of norm `|D|` in Gross's ternary lattice
  `{y ∈ ℤ + 2O_i : trd y = 0}`.
- So `#Emb(O_D, O_i)` is a representation number, read off one ternary theta series per class.
- `m_i(D) = #Emb·u_D/w_i`, with `u_D = |O_D^×|/2`.

### 2.2 Asserted `[script]`

1. **Calibration.** The ternary counts equal the brute-force optimal-embedding counts of `optimal_embeddings.py` for
   every fundamental `|D| ≤ 103`, at 13–20 discriminants per level.
2. **Eichler.** Every `m_i(D)` is an integer, and `Σ_i m_i(D) = 2h(D)`, at 57,807 pairs `(p, D)`.
3. **The mirror.**
   - `m_{σ(i)}(D) = m_i(D)` for every `D` computed (`|D| ≤ 30000`), where `σ` is the isometry pairing of the cells (1.328).
   - So `e(D)` lies in the mirror-invariant face `Δ^σ`. This is the simplex on the `σ`-orbits, and its vertices are
     the orbit barycentres.
4. **Dimension.**
   - The number of `σ`-orbits is `1 +` the total dimension of the newform orbits of level `p` with `a_p = +1`, read
     from PARI's `mfeigenbasis`.
   - The even orbits are `[1]` at 11, 17, 19; `[2]` at 43; `[3]` at 53, 61; `[1, 2]` at 67, 73; `[1, 5]` at 89;
     `[1, 4]` at 109; `[1, 2, 3]` at 113; `[7]` at 163; and `[10]` at 197.
5. **Odd modes.** For the six curves of the table with root number `−1` (conductors 43, 53, 61, 89, 163 and 197),
   `t_D = 0` for every `D`.
6. **The rank-two hyperplanes.**
   - For each curve of root number `+1`, the `D` with `t_D = 0` are listed in the output.
   - They include the eight rank-two twists of STRUCTURES 1.322: `−47` and `−103` at 11, `−23` and `−83` at 19, `−83`
     and `−131` at 67, `−59` and `−67` at 109.
   - At the levels with `h = 2` (11, 17, 19) there is one cusp direction. There `t_D = 0` exactly when `e(D) = μ_0`:
     **the rank-two `D` sit exactly at the equilibrium.**
7. **Vertices.**
   - The distinct points `μ_D` are sorted into vertices of their convex hull and the rest.
   - Each vertex comes with a rational linear functional that is maximal there and only there.
   - Each non-vertex comes with a rational convex combination of other points.
   - Linear programs propose both; the certificates are checked in exact arithmetic.

### 2.3 The table

`|D| ≤ 30000`. In the columns:
- "pure" is the number of `σ`-orbits that carry a whole Gross point (all `m_i(D)` on one orbit) for some `D`;
- "zeros" counts `t_D = 0` for the rational curve of root number `+1`;
- "at `μ_0`" counts `e(D) = μ_0` exactly;
- "RMS exp." is the slope of `log(RMS distance)` against `log|D|` over dyadic windows from 128 `[computed]`;
- "`⟨dist²√|D|⟩`" is the mean of `|μ_D − μ_0|²·√|D|` on the last window `[computed]`.

| `p` | `h` | orbits | `#D` | pure | hull vertices | zeros | at `μ_0` | RMS exp. | `⟨dist²√\|D\|⟩` |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 2 | 2 | 4178 | 2/2 | 2 (`−3`, `−4`) | 332 | 332 | −0.29 | 2.03 |
| 17 | 2 | 2 | 4305 | 2/2 | 2 (`−3`, `−7`) | 614 | 614 | −0.24 | 1.65 |
| 19 | 2 | 2 | 4338 | 2/2 | 2 (`−4`, `−7`) | 489 | 489 | −0.27 | 1.57 |
| 43 | 4 | 3 | 4455 | 3/3 | 3 | — | 70 | −0.25 | 1.80 |
| 53 | 5 | 4 | 4472 | 4/4 | 4 | — | 18 | −0.26 | 2.16 |
| 61 | 5 | 4 | 4480 | 4/4 | 4 | — | 41 | −0.22 | 1.96 |
| 67 | 6 | 4 | 4491 | 4/4 | 4 | 595 | 26 | −0.24 | 1.99 |
| 73 | 6 | 4 | 4500 | 4/4 | 4 | 695 | 59 | −0.24 | 1.85 |
| 89 | 8 | 7 | 4503 | 6/7 | 15 | 555 | 4 | −0.23 | 2.82 |
| 109 | 9 | 6 | 4518 | 6/6 | 6 | 678 | 6 | −0.24 | 2.18 |
| 113 | 10 | 7 | 4517 | 7/7 | 7 | 651 | 0 | −0.22 | 2.42 |
| 163 | 14 | 8 | 4528 | 8/8 | 8 | — | 0 | −0.24 | 2.26 |
| 197 | 17 | 11 | 4522 | 9/11 | 34 | — | 0 | −0.23 | 2.67 |

### 2.4 Extreme points

`[script]` for the vertex sets; `[reading]` for the explanation.

- **The vertex set.** At 11 of the 13 levels every `σ`-orbit carries a whole Gross point for some `D`.
  - The hull is then the whole mirror-invariant simplex `Δ^σ`, and its vertices are exactly the pure points.
  - The first such `D` are the small class numbers: `−3` and `−4` at the corners, and `−7, −8, −11, −19, −43, −67,
    −163`, together with a few `D` of class number 2.
- **The example of §4.** At 11, `D = −3, −67, −235, −427` all give the hexagonal-corner vertex, and `D = −4, −91, −163,
  −232, …, −5107` give the square-corner vertex.
- **Two levels miss orbits.** At 89 the orbit `{6}`, and at 197 the orbits `{1, 2}` and `{14}`, never carry a whole
  Gross point for `|D| ≤ 30000`.
  - Their hulls have extra vertices, which are not pure: 15 at 89 (the deepest at `D = −6883`) and 34 at 197 (the
    deepest at `D = −27883`).
  - The hull grows slowly toward the missing corners.
- **Is every class a vertex?** No undoubled class is ever a vertex by itself, since `μ_D` is mirror-symmetric. The
  candidate vertex is the midpoint of the pair. At 11 levels every doubled class and every mirror pair is a vertex. At
  89 and 197 the orbits named above are not vertices within the range; all the others are.
- **Pure points are finite in number.** `[reading]`
  - A pure point lies at a fixed positive distance from `μ_0`, so equidistribution leaves only finitely many at each
    level.
  - The bound for `|D|` is ineffective through Siegel's theorem.
  - At `h = 2` they persist far: 55 at 17, up to `D = −29755`, and 33 at 19, up to `D = −27955`. Every one has small
    `h(D)/√|D|`, between 0.08 and 0.6 and mostly near 0.1–0.2, which is the regime where `L(1, χ_D)` is small and the
    fluctuation `t_D/2h(D)` is large.

### 2.5 The rank-two `D` on `ψ^⊥`

- `t_D = 0` puts `μ_D` on the hyperplane `ψ^⊥` through `μ_0`. `[script]`
- At 11, 17 and 19 that hyperplane meets the segment `Δ^σ` in the single point `μ_0`.
- `e(D) = μ_0` exactly requires `t_D = 0` for every even newform orbit at once.
  - For an orbit of dimension `d`, `t_D` lies in a ring of rank `d` over `ℤ`, and it vanishes together with all its
    Galois conjugates.
  - At 43, `e(D) = μ_0` at 70 `D` with `|D| ≤ 30000`, for example `−447, −487, −692, −703, −827`. These are the `D`
    with `L(43b ⊗ χ_D, 1) = 0` for both conjugate forms of the 2-dimensional orbit 43b (Gross's formula holds for each
    newform of level `p`; Gross 1987). `[classical]` for the equivalence; `[script]` for the points.
  - At 113 three orbits must vanish at once, and no `D` does.
- **Figure 1** (`docs/figures/convex-hulls/gross_points_43.svg`). The triangle `Δ^σ` at 43 with the points `μ_D`,
  `|D| ≤ 5000`, shaded by `log|D|`. The dashed lines are the two conjugate hyperplanes of 43b, drawn from floating-point
  eigenvectors. They meet only at the equilibrium, which is where the `D` with `e(D) = μ_0` sit.

![Gross points at 43](figures/convex-hulls/gross_points_43.svg)

### 2.6 Decay, and the frequency of zeros

`[computed]`; to look at, not asserted.

**Rate.**
- The RMS distance over dyadic windows decays like `|D|^{−0.22}` to `|D|^{−0.29}` (mean about `−0.24`).
- The window means of `|μ_D − μ_0|²·√|D|` are flat from `|D| ≈ 500` to 30000 at every level, between 1.5 and 2.9 by
  level. This is the behaviour of an RMS rate `C_p·|D|^{−1/4}`.
- Pointwise least squares on `log|μ_D − μ_0|` gives slightly steeper slopes, from −0.25 to −0.32. That fit is biased by
  the logarithm of small values.
- The maximum of `|μ_D − μ_0|·|D|^{1/4}` per window grows slowly, reaching 4–11 in the last window.

**Classical frame.** `[classical]` and `[reading]`.
- By Gross's formula, the component of `μ_D − μ_0` along an even eigenform `f` has square proportional to
  `√|D|·L(f, 1)·L(f ⊗ χ_D, 1)/h(D)²`. Hence:
  - Under the Lindelöf hypothesis for `L(f ⊗ χ_D, 1)` and GRH for `L(1, χ_D)`, the decay is `|D|^{−1/4+ε}`.
  - The *convexity bound* `L(f ⊗ χ_D, 1) ≪ |D|^{1/2+ε}` gives no decay at all.
- "Convexity" there is Phragmén–Lindelöf convexity of `log|L|` in `Re s`, not a convex hull.
- Equidistribution as `|D| → ∞` is equivalent to a subconvex bound for these twists, which Duke–Friedlander–Iwaniec
  (Invent. Math. 112 (1993)) proved in the conductor aspect of the character.
- This is the analogue, for the supersingular points, of Duke's equidistribution of CM points (Invent. Math. 92
  (1988)), which goes through Iwaniec's bound for coefficients of half-integral weight (Invent. Math. 87 (1987)). See
  also Michel (Ann. of Math. 160 (2004)) and Michel–Venkatesh (Publ. IHÉS 111 (2010)).

**Frequency of zeros.**
- For the rational curves of root number `+1`, the number of `t_D = 0` up to `X` grows like `X^{0.86}` to `X^{0.95}`
  over `1875 ≤ X ≤ 30000`. For example, 26, 52, 96, 178 and 332 at 11 for `X = 1875 · 2^k`.
- Conrey–Keating–Rubinstein–Snaith (2002) conjecture `X^{3/4}` times a power of `log X`. The range is too short to
  separate the exponent from the logarithmic factor and lower-order terms.
- The counts of exact equilibrium points fall with the total dimension of the even part: 300–600 at dimension 1, 70 at
  dimension 2, 18–59 at dimensions 3 and `1 + 2`, 4–6 at `1 + 4` and `1 + 5`, and 0 at 6, 7 and 10. `[reading]` A
  `t_D` of size `|D|^{1/4}` in a rank-`d` lattice vanishes with probability about `|D|^{−d/4}`. This orders the counts
  the same way. It is a heuristic, not a theorem.

**Figure 2** (`docs/figures/convex-hulls/gross_points_11.svg`).
- At 11, the displacement along `ψ(11a1)` against `log|D|` for `|D| ≤ 10000`.
- The dashed curves are `±2r|D|^{−1/4}`, where `r = 1.43` is the RMS of the displacement times `|D|^{1/4}` for
  `|D| ≥ 1000`.
- The orange points on the axis are the `D` with `t_D = 0`.

![Displacement at 11](figures/convex-hulls/gross_points_11.svg)

## 3. Mordell–Weil lattices of the rank-two and rank-three twists

`scripts/numerics/convex_hulls/mordell_weil_cells.py`; output `mordell_weil_cells.out`.

**Exact `[script]`.**
- The minimal models of `elltwist(E_0, D)` and the conductors agree with RANK-TWO §2.1 and RANK-THREE §2.
- `ellrank` gives `r` independent points, saturated by `ellsaturation` at every prime `≤ 200`.
- Each corpus generator is an integer combination of the reduced basis, checked by point arithmetic. The integer
  coefficients are proposed by the height pairing, and the identity of points is checked exactly.
- The change of basis has determinant `±1` in eleven cases. **In the twelfth it does not:** the generators listed for
  `11a1 ⊗ χ₋₁₀₀₇` in RANK-THREE §2 span a sublattice of index 3. A saturated basis is
  `(3463, 169944)`, `(−2950, 169944)`, `(35248/9, 5577256/27)`.

**Computed `[computed]`.**
- The Néron–Tate Gram matrix, in PARI's `ellheight` normalisation (the one in the BSD formula; the regulators agree with
  the corpus tables to all printed digits, except as noted).
- An obtuse superbase by Selling's reduction, and the Voronoi cell from the Voronoi-relevant vectors. The cell volume is
  `√Reg`.
- In rank 2 the cell is a hexagon unless the reduced basis is orthogonal, in which case it is a rectangle. The lattice's
  shape `τ = (⟨b₁, b₂⟩ + i√Reg)/⟨b₁, b₁⟩` lies in the closed modular triangle. A square cell would sit at the corner
  `i`, and a regular hexagon at `ρ`.
- In rank 3 the cell is one of Fedorov's five parallelohedra (Fedorov 1885; Voronoi 1908), read off the numbers of
  facets and vertices.

| twist | rank | `Reg` | cell | shape / Selling min/max |
|---|---|---|---|---|
| `19a1 ⊗ χ₋₂₃` | 2 | 0.944430 | hexagon | `τ = −0.165 + 1.008i` |
| `11a1 ⊗ χ₋₄₇` | 2 | 1.702859 | hexagon | `τ = −0.363 + 0.945i` |
| `11a1 ⊗ χ₋₁₀₃` | 2 | 5.426315 | hexagon | `τ = 0.318 + 1.490i` |
| `19a1 ⊗ χ₋₈₃` | 2 | 3.225353 | hexagon | `τ = 0.080 + 1.174i` |
| `109a1 ⊗ χ₋₅₉` | 2 | 3.713210 | hexagon | `τ = 0.237 + 1.716i` |
| `67a1 ⊗ χ₋₈₃` | 2 | 1.130629 | hexagon | `τ = 0.228 + 1.036i` |
| `109a1 ⊗ χ₋₆₇` | 2 | 1.720431 | hexagon | `τ = 0.455 + 1.306i` |
| `67a1 ⊗ χ₋₁₃₁` | 2 | 2.775432 | hexagon | `τ = −0.058 + 1.063i` |
| `37b1 ⊗ χ₋₁₃₉` | 3 | 5.121788 | truncated octahedron (14 facets, 24 vertices) | 0.070 |
| `11a1 ⊗ χ₋₈₂₄` | 3 | 9.638331 | truncated octahedron | 0.038 |
| `11a1 ⊗ χ₋₁₀₀₇` | 3 | 4.828662 | truncated octahedron | 0.044 |
| `17a1 ⊗ χ₋₁₁₃₁` | 3 | 20.286089 | truncated octahedron | 0.020 |

**Pattern.** None beyond genericity.
- All twelve cells have the generic Voronoi type: a hexagon in rank 2, and in rank 3 the truncated octahedron, with all
  six Selling parameters positive.
- The degenerate types (rectangle; elongated or rhombic dodecahedron, hexagonal prism, cuboid) require exact linear
  relations among height pairings. The smallest ratio of Selling parameters is 0.02, far from 0 at this precision.
- The rank-two shapes lie inside the modular triangle, away from both corners. Two are close to the arc `|τ| = 1`
  (`|τ| = 1.012` and `1.021`), where the two shortest vectors have nearly equal height. `[computed]`

**Correction to `docs/RANK-THREE.md` §2.** `[script]`
- For `11a1 ⊗ χ₋₁₀₀₇` the table lists `Reg = 43.457955`, which is `9 × 4.828662`. That is the regulator of the listed
  generators, which have index 3.
- With the saturated regulator 4.828662, `L‴(1)/6 = 17.758355` gives `#Ш_an = 1.000…` (40 digits). With the listed
  regulator it would give `1/9`. `[computed]`
- So the claim `#Ш_an = 1` stands, while the generators and `Reg` in that row, and the phrase "saturated at primes up to
  100", need correcting.

## 4. Heegner points of 37a1 on one line

`scripts/numerics/convex_hulls/heegner_37a.py`; output `heegner_37a.out`. Here `E = 37a1`, with
`E(ℚ) = ℤP`, `P = (0, 0)`, trivial torsion and root number `−1`.

**The computation.**
- For each fundamental `D` with `−1000 ≤ D < 0` and 37 split (150 discriminants), fix `β² ≡ D (mod 148)`.
- Choose one Heegner form `[A, B, C]` (`37 | A`, `B ≡ β mod 74`) in each class of `Pic(O_D)` (Gross–Kohnen–Zagier
  1987).
- Sum `φ(τ) = Σ aₙ/n·qⁿ` over these forms, at 256 bits.
- Map the sum to `E` with `ellztopoint`.

**Asserted `[script]`.**
1. **The points.** Each `y_D` is `n_D·P` exactly. The coordinates, recognised as rationals, lie on `E` and equal
   `ellmul(E, P, n_D)`. When `n_D = 0`, the sum is a lattice point to 60 digits (`[computed]` for the analytic step).
2. **The coordinates are the coefficients of a weight-3/2 form.**
   - Kohnen's plus space `S⁺_{3/2}(148)` (PARI `mfkohnenbasis`) has dimension 2.
   - Let `g` be the eigenvector of `T⁺(9)` with eigenvalue `a_3(37a1) = −3`, scaled to coprime integers. Then
     `n_D = −u_D·c_g(|D|)` at all 150 discriminants, with `u_D = 3, 2` at `D = −3, −4` and `1` otherwise.
   - The other eigenvector (37b1) vanishes at every split `D`.
3. **Torsion.** `n_D = 0` exactly when `c_g(|D|) = 0`. This happens at 25 discriminants: `−95, −104, −107, −139, −184,
   −215, −248, −255, −344, −391, −548, −551, −552, −699, −728, −744, −767, −804, −824, −839, −879, −935, −959, −971,
   −995`.
   - There the twist `37a1 ⊗ χ_D` has root number `+1`, and Gross–Zagier gives `L(37a1 ⊗ χ_D, 1) = 0`, since
     `L′(37a1, 1) ≠ 0`. So its analytic rank is at least 2. `[classical]`

**The first coordinates.**

| `D` | −3 | −4 | −7 | −11 | −40 | −47 | −67 | −71 | −83 | −84 | −95 | −115 | −123 | −136 | −379 | −667 | −691 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `n_D` | −3 | −2 | 1 | −1 | −2 | 1 | −6 | −1 | 1 | 1 | 0 | 6 | −3 | −4 | −7 | −10 | −10 |
| `c_g(\|D\|)` | 1 | 1 | −1 | 1 | 2 | −1 | 6 | 1 | −1 | −1 | 0 | −6 | 3 | 4 | 7 | 10 | 10 |

**Observed `[computed]`.**
- `√|D|·L(37a1 ⊗ χ_D, 1)/c_g(|D|)² = 4.902778763974` at the first 32 `D` with `c ≠ 0`. This is Waldspurger's theorem
  in the form of Kohnen–Zagier (1981).
- So `n_D² ∝ √|D|·L(37a1 ⊗ χ_D, 1)`, as Gross–Zagier requires.
- At `D = −67`, `n_D = −6`. This is the Heegner point behind T019 (1.333), where `#Ш(37a1 ⊗ χ₋₆₇) = 9`.

**What collinearity says.** `[classical]` and `[reading]`.
- In rank one, `E(ℚ) ⊗ ℝ` is a line, so the collinearity of the `y_D` is automatic.
- The content of Gross–Kohnen–Zagier is that the coordinates `n_D` on the line are the Fourier coefficients of one
  modular form. Here that is a Jacobi form of weight 2 and index 37, or equivalently (Eichler–Zagier) the weight-3/2
  form `g`.
- Since Kolyvagin (1988), "even when the rank is at least 2" adds nothing in the sign `−1` case. Either
  `L′(E, 1) ≠ 0`, and then the rank is 1, or `L′(E, 1) = 0`, and then every `y_D` is torsion (Gross–Zagier), so the
  line is `{0}`.
- In the sign `+1` case the `y_D` lie in the different groups `E^D(ℚ)`, and no common line is asserted.

## 5. Newton polygons

`scripts/numerics/convex_hulls/newton_polygons.py`; output `newton_polygons.out`; `[script]` throughout.

**Good primes.**
- Take the 14 curves of prime conductor `N` in `voronoi_configurations.py`'s table and each of the 13 level primes
  `ℓ ≠ N`.
- The Newton polygon of `x² − a_ℓ x + ℓ` at `ℓ` is the lower hull of `(0, 1)`, `(1, v_ℓ(a_ℓ))`, `(2, 0)`. It is one
  segment of slope `−½` exactly when `ℓ | a_ℓ`. Otherwise it is two segments, of slopes `−1` and `0`.
- `ℓ | a_ℓ` happens exactly when `j(E) mod ℓ` is a root of the supersingular polynomial `ss_ℓ`, i.e. when `E mod ℓ` is
  one of the configurations at level `ℓ`.
- Among the `14 × 12` pairs this happens five times, each with `a_ℓ = 0`: the curves of conductor 11 (at 19), 17 (at
  11), 53 (at 11), 113 (at 11) and 163 (at 17).

**The curve's own level.**
- At `ℓ = N` every curve has multiplicative reduction, of Kodaira type `I_n` with `n ≥ 1`.
- `a_N = ±1` equals the root number, which is K13's mirror parity.
- The Euler factor `1 − a_N T` has degree 1, so there is no quadratic Frobenius polynomial, and `E mod N` is a nodal
  cubic, not a supersingular curve.

**The configurations at level `p`.**
- `ss_p` is computed as the radical of the resultant of Hasse's polynomial (Legendre form) with the `λ`-to-`j` map.
- Its irreducible factors over `𝔽_p` have degree 1 or 2.
- It has exactly `h` distinct roots, and the multiplicities in the resultant are 2 at `j = 0`, 3 at `j = 1728` and 6
  elsewhere.
- The roots in `𝔽_p` number exactly the doubled cells, i.e. the fixed points of the isometry pairing. This is K12, now by
  direct count rather than through `ν/2`.
- `j = 1728` is a root exactly when a class has `w = 2`, and `j = 0` exactly when a class has `w = 3`.
- For each root, a curve with that invariant over `𝔽_{p²}` has trace of Frobenius divisible by `p` (`±2p` here). So the
  polygon of `x² − tx + p²` is one segment, of slope `½` per power of `p`.

**Restatement of RANK-LADDER §5 item 3.** The original says that the configurations "sit where the Newton polygon does
not break", next to "`E` is supersingular at `p`". For a curve of conductor `p` that is not meaningful at `p` itself,
since `E` has bad reduction there. The correct statements are:
- The configurations at `p` are the supersingular curves over `𝔽̄_p` (Deuring). Each has a single-sloped Frobenius
  polygon, by definition.
- A curve `E` of any conductor `N` has a single-sloped polygon at a good prime `ℓ` exactly when `E mod ℓ` is one of the
  configurations at level `ℓ`.
- `E` is tied to the configurations at its own level `N` by Jacquet–Langlands (its Brandt eigenvector `ψ_E`), not by
  reduction.

## 6. Scripts

| Script | Asserts | Time |
|---|---|---|
| `unit_hulls.py` | units' Gram circulants at 13 levels; the 24-cell and the 6,6-duopyramid by exact face lattices | 2 s |
| `gross_points.py [X]` | ternary counts = brute-force embeddings; Eichler; mirror symmetry of `e(D)`; orbit dimension = even newforms; odd modes vanish; the 1.322 zeros; certified hull vertices | 50 s at `X = 30000` |
| `gross_points_figure.py` | none (draws the two figures) | 5 s |
| `mordell_weil_cells.py` | models, conductors, saturation, corpus generators as exact combinations (index 1, and 3 at `−1007`) | 1 s |
| `heegner_37a.py [Dmax]` | `y_D = n_D P` exactly; `n_D = −u_D c_g(\|D\|)` at 150 `D`; 37b1 coefficients vanish at split `D` | 10 s |
| `newton_polygons.py` | slopes ⇔ `ℓ \| a_ℓ` ⇔ `j mod ℓ` supersingular; multiplicative reduction at `N` with `a_N` = root number; `ss_p`: `h` roots, `𝔽_p`-roots = doubled cells, Frobenius traces divisible by `p` | 3 s |

All are run from the workshop root with
`python -I scripts/numerics/convex_hulls/<script> tau-track/TauTrack/TernarySplit`. The TernarySplit
argument is omitted for `mordell_weil_cells.py` and `heegner_37a.py`. Every run is inside a memory-capped
`systemd-run` scope.
