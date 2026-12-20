# The corners programme: one geometric object behind BSD at prime level (16 Dec 2026)

The owner's direction:
- ground the work in the corners of the modular triangle (STRUCTURES 1.324, VOLUMES §12, `docs/CORNERS-MAP.md`);
- fill every gap that can be described by polyhedra under torsion and their equilibrium;
- read "all configurations at once, with all their symmetries" as a partition function counting shapes;
- build towards the conjecture of 1.251, that our lattice identities and Tate's form of BSD describe the same thing.

This document fixes the object, states what is checked, and names the classical results each piece reaches. Checks:
`scripts/numerics/corners/equilibrium/partition_function.py`, all exact and asserted. Lean lanes are listed in §7.

## 1. The object at prime level `p`

Let `B` be the quaternion algebra over `ℚ` ramified exactly at `p` and `∞`.

- **Configurations.** The `h` classes of maximal orders `O_1, …, O_h` of `B`.
  - Each is a four-dimensional lattice: its elements with the reduced norm as quadratic form.
  - Its symmetry group is the unit group `O_i^×`, of order `2w_i`, with `w_i ∈ {1, 2, 3}` for `p > 3`.
  - At `p = 2` there is one class, the Hurwitz order. Its 24 units form `2T`, and they are the vertices of the
    24-cell, the Voronoi cell of `D₄`.
- **Corners.** The configurations with extra symmetry are the classes with `w = 2` and `w = 3`.
  - They exist exactly when `p` is inert in `ℚ(i)` or in `ℚ(ρ)`.
  - They are the endomorphism rings of `E_i` (`j = 1728`) and `E_ρ` (`j = 0`) reduced modulo `p`: the square and
    hexagonal corners of the modular triangle, made supersingular.
- **Volume.**
  - Eichler's mass is `M = Σ 1/w_i = (p − 1)/12`. It is a value of `ζ(−1)` and is not an integer.
  - The class number `h` is the mass plus the corner defects (1.324): `h = M + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)]`.
  - Also `h = genus(X₀(p)) + 1`. This is the other face of the same Gauss–Bonnet count.
- **Partition functions.** For each pair of configurations,
  `θ_ij(q) = Σ_{x ∈ I_i^{−1}I_j} q^{nrd(x)}`.
  - With `q = e^{−β}` this is the Boltzmann sum of a particle on the lattice `I_i^{−1}I_j`, with energy the norm.
  - The Brandt matrices `B(m)_ij = r_ij(m)/(2w_j)` are its Hecke operators.

## 2. Equilibrium and fluctuations

**Equilibrium.** Average over all configurations at once, each weighted by `1/|symmetry|`:

`Σ_{i,j} θ_ij/(w_i w_j) = M²·(1 + (24/(p − 1)) Σ_m σ_p(m) q^m)`.

This is the weight-two Eisenstein series of `Γ₀(p)` (Eichler; the quaternionic case of Siegel–Weil). Checked at 13
levels to `q^120`. Equivalently, the constant vector is an eigenvector of every `B(m)`, with eigenvalue `σ_p(m)`.

**Fluctuations.**
- A single configuration deviates from the equilibrium by a cusp form.
- The Brandt matrices split these deviations into eigenmodes `ψ_E`, one for each isogeny class of elliptic curves of
  conductor `p`. This is Eichler's basis problem, the Jacquet–Langlands correspondence for `B`.
- Each mode has mean zero for the mass measure, `Σ_i ψ_E(i)/w_i = 0` (checked at 13 levels).
- So every elliptic curve of conductor `p` is a fluctuation mode of the ensemble of configurations, and `a_m(E)` is
  its eigenvalue under `B(m)`.

## 3. The partition function as a count of shapes

Eichler's trace formula, in the form checked here, for `m` prime to `p`:

`Σ_E a_m(E) = (p − 1)/12·[m a square] + ½ Σ_{s² < 4m} H_p(4m − s²) − σ(m)`,

where `H_p(N) = Σ_{f² | N} h(d)/u(d)·(1 − (d/p))`. The sum runs over the discriminants `d = −N/f²` of conductor
prime to `p`, and `u(−4) = 2`, `u(−3) = 3`, `u(d) = 1` otherwise.

- **The shapes.** `H_p` counts two-dimensional shapes: orders in imaginary quadratic fields, equivalently CM
  elliptic curves or lattices in the plane with complex multiplication.
- **The weights.** Each shape is weighted by `1/|Aut|`, which is `½` at the square corner and `⅓` at the hexagonal
  corner. The factor `1 − (d/p)` counts how the shape fits into the configurations at `p`. Each element of trace
  `s` and norm `m` in some `O_i` is a shape placed into a configuration.
- **The reading.** The sum of `a_m` over all curves of conductor `p` equals
  - the volume term,
  - plus the symmetry-weighted count of all shapes of trace `s` and norm `m`,
  - minus the equilibrium.
- **Checks.**
  - 1527 identities `tr B(m) = (shape count)` from the Brandt data at 13 levels, `m ≤ 120`.
  - 3013 identities from PARI's Hecke traces, independent of the Brandt data, for every prime `5 ≤ p < 400` and
    `m ≤ 40`.
- **Classical names.** Eichler (1955); the Eichler–Selberg trace formula; Hurwitz's class-number relations. At level
  one the same count gives the Kronecker–Hurwitz relation
  `Σ_{s ∈ ℤ} H(4m − s²) = 2σ(m) − Σ_{d | m} min(d, m/d)`, with `H(0) = −1/12`. For example, at `m = 1`:
  `H(4) + 2H(3) + 2H(0) = ½ + ⅔ − ⅙ = 1`.

## 4. Torsion is the numerator of the volume

**Mazur (1977).** The Eisenstein ideal of the Hecke algebra of level `p` has index `n = num((p − 1)/12)`, the
numerator of the volume.
- Every elliptic curve of conductor `p` has `#E(ℚ)_tors | n`.
- Checked:
  - for 87 isogeny classes of prime conductor below 2000;
  - the congruence `a_ℓ ≡ 1 + ℓ (mod q)` for every prime `q | n`, at `ℓ = 2, 3, 5` and every prime
    `5 ≤ p < 600` (456 congruences).
- **The mode agrees with equilibrium to precision exactly `#E(ℚ)_tors`.** For each curve the eigenvector `ψ_E` is
  congruent to a constant vector modulo exactly `#E(ℚ)_tors`, and to nothing larger (13 curves; 1.318 found this on
  14 eigenlines). The values:

| `p` | `#E(ℚ)_tors` | `num((p − 1)/12)` |
|---|---|---|
| 11 | 5 | 5 |
| 17 | 4 | 4 |
| 19 | 3 | 3 |
| 73 | 2 | 6 |
| 89 | 2 | 22 |
| 113 | 2 | 28 |

In the working picture, torsion measures how closely a fluctuation mode can sit on the equilibrium, and it is bounded
by the volume.

## 5. Corners, central values and Tate's BSD

**Gross (1987).** Let `e_D` be the sum of the configurations into which the order of discriminant `D` embeds: the
shape `D` placed into the ensemble. Then

`L(E, 1)·L(E ⊗ χ_D, 1) = c_D·⟨ψ_E, e_D⟩²`,

where `c_D = (f, f)/(u_D²·√|D|·⟨ψ_E, ψ_E⟩) > 0`, with `(f, f)` the Petersson norm of the newform (Gross 1987, §11,
in his normalisation). This is the case of Waldspurger's
theorem for `B`.
- At `D = −3, −4` the shape is a corner, and `e_D` is the corner configuration.
- So the central value is the square of the mode's amplitude at the corner (1.324: 12 cases, all asserted). In Lean:
  `GrossPrime/SmallD`.

**Tate's form of BSD at rank 0.** `L(E^D, 1)/Ω = #Ш·∏c_v/#E^D(ℚ)²_tors`. With Gross's formula, the lattice quantity
`⟨ψ_E, e_D⟩²` determines `#Ш(E^D)·∏c_v/#tors²`.
- This is the precise sense in which a lattice identity and Tate's BSD describe the same number.
- The conjecture of 1.251, as formalised (`SiegelMetaplecticTateEquivalenceConjecture`), is equivalent to BSD
  itself, because `matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha` holds for every datum.
- The programme's content is the instances in which the lattice side is computed and BSD follows. Lane C (§7) aims
  at strong BSD for a corner twist with `#Ш` read off `ψ_E(corner)²`.

**Ranks 1 to 3.**
- At split primes the corner is an elliptic point of `X₀(p)`: a Heegner point. Gross–Zagier replaces the square of a
  lattice amplitude by the height of a point (1.211, 1.324).
- The rank rule `ord L(f ⊗ χ_D) = [N split] + 2[t_D = 0]` (1.322, 1.323, 1.325) is the same statement across all
  `D`.

## 6. Both sides are volumes

- **The lattice side is a Tamagawa number.**
  - Siegel's mass formula is the statement `τ(SO(Q)) = 2`.
  - Eichler's mass `(p − 1)/12` is the corresponding volume for `B^×`.
  - Weil's conjecture on Tamagawa numbers is proved (Langlands, Lai, Kottwitz).
- **The BSD side is a Tamagawa number.**
  - Bloch (Invent. Math. 58 (1980)) recast BSD as a statement about Tamagawa numbers.
  - Bloch and Kato (1990) made this the Tamagawa number conjecture for motives. BSD is its case `h¹(E)(1)`.
- **The bridge.** Both sides are volumes of adelic quotients. The classical bridge between them at the central point
  is Waldspurger's theorem, with Gross's formula as its quaternionic, prime-level form. The programme makes that
  bridge explicit, configuration by configuration, with the corners as the first and most symmetric cases.

## 7. Lanes (16 Dec 2026)

| Lane | Branch | Content | Status |
|---|---|---|---|
| Integers from the triangle | `deep/corners-integers` | genus of `X₀(N)` as a corner count; class number = mass + corners = genus + 1 at the `MassFormula` levels; `PSL₂(ℤ/N) ≅ (2,3,N)` for `N = 3, 4, 5`; `2T ≅ SL₂(𝔽₃)` | merged (1.331) |
| Four curves on the corners | `deep/corners-fourcurves` | `T(E_i × E_i) = ⟨2⟩²`, `T(E_ρ × E_ρ) = A₂` in Lean; Shioda–Mitani beyond the corners | merged (1.330) |
| Corners decide the twists | `deep/corners-twists` | the inert corner rule from `SmallD`; weak and strong BSD for corner twists of rank 0; the vanishing cases; a split torsion instance | merged (1.332): weak BSD at conductor 99 |
| Equilibrium, shapes, torsion | this branch | §2–§4, numerics asserted | done here |
| Trace formula and torsion in Lean | `deep/corners-trace` | §3 and §4 as theorems at the TernarySplit levels; equilibrium and mean-zero modes in general | merged (1.334) |

**Next Lean target from §3.** Eichler's trace formula as a finite identity per level and per `m`, using TauCeti's
`hurwitzClassNumber` and the Brandt data of `TernarySplit/`. This would make "the curves are fluctuations of a
partition function of shapes" a theorem at our levels, with the corner weights `½` and `⅓` visible in the statement.

## 8. The configurations as polytopes, and the mirror

`scripts/numerics/corners/equilibrium/voronoi_configurations.py`, all asserted at the 13 levels. Each class `O_i`,
with the trace form `trd(x ȳ) = 2 nrd(x)`, is a four-dimensional lattice. Its Voronoi cell is a 4-polytope.

- **Equal volume.** Every `O_i` at level `p` has determinant `p²`, since they form one genus, so every cell has volume
  `p`. This is the owner's "membrane of fixed volume": the configurations differ in shape, not in volume.
- **Kissing number = symmetry.** The vectors of norm 1 are the units, so the kissing number of `O_i` is
  `|O_i^×| = 2w_i`.
  - It is 2 for a generic cell, 4 at the square corner and 6 at the hexagonal corner. The corners are the
    configurations where the most neighbours touch.
  - The volume is a total inverse kissing number: `Σ_i 1/kiss(O_i) = (p − 1)/24`.
  - Calibration: the Hurwitz order (`p = 2`) is `D₄`, with kissing number 24 (`2T`), Voronoi cell the 24-cell
    (24 facets), and symmetry group `W(F₄)` of order 1152.
- **Facets.** At the 13 levels, the Voronoi-relevant vectors (Voronoi 1908) give 24 facets for every cell except
  the square corner, which has 12. This is asserted at those levels; no general statement is claimed.
- **Doubled symmetry.** `|Aut(O_i)|` is either `|O_i^×|²` or `2|O_i^×|²`.
  - The cells with the doubled symmetry number `ν/2`, where `ν = h(−4p) + [p ≡ 3 (4)]·h(−p)` counts the fixed points of
    the Fricke involution. They are the classes whose supersingular `j` lies in `𝔽_p` (Deuring).
  - So `genus(X₀(p)/w_p) = (h − #doubled)/2`.
  - At Ogg's primes, which are the primes dividing the order of the Monster (VOLUMES §12.6), every cell carries the
    doubled symmetry.
- **The mirror.**
  - The cells without doubled symmetry pair off by isometry: conjugate maximal orders, `j ↔ j^p`. The doubled cells
    are isometric to no other cell.
  - The pairing commutes with every Brandt matrix.
  - Each curve's fluctuation mode `ψ_E` is **even** under the mirror when the root number of `E` is `+1`, and **odd**
    when it is `−1`. An odd mode vanishes on every doubled cell, the corners included. Checked for 14 curves at the
    13 levels.
  - The mirror is the Hecke operator at the ramified prime: the Brandt matrix `B(p)` is exactly the permutation
    matrix of the pairing (asserted at the 13 levels). Classically it is Frobenius on the supersingular points,
    `j ↦ j^p` (Gross 1987, §2). It acts on the mode of `E` by `a_p(E) = ±1`, and at prime level `a_p(E)` is the root
    number (`a_p = −w_p`, `ε = −w_p` for the Fricke eigenvalue `w_p`).
- **Reading.**
  - The curves of root number `−1`, which are the curves of odd analytic rank, are the chiral fluctuations: they
    distinguish a configuration from its mirror image. When the analytic rank is one, the Heegner point has infinite
    order (Gross–Zagier) and the rank is one (Kolyvagin). When it is three or more, the Heegner point is torsion
    (1.323, 1.325).
  - The curves of even rank are achiral.
  - The vanishing of `ψ_E` at the corners for sign `−1` (1.324, 3a) is this parity: the corners are mirror-symmetric
    cells.

## 9. The places: the same configurations seen from each prime and from infinity

The owner, 16 Dec 2026: the picture is "like tiling different levels of infinity". In standard terms, "levels of
infinity" in set theory means cardinalities. Here the matching notion is the **places** of `ℚ`. There is one place
at infinity and one at each prime, and each place has its own space with its own boundary at infinity. The
configurations at level `p` tile each of these spaces in turn. `scripts/numerics/corners/equilibrium/voronoi_configurations.py`
parts 7 and 8 assert the prime places at the 13 levels.

| Place | Space | Its boundary at infinity | The configurations there | The corners there |
|---|---|---|---|---|
| `∞`, on `GL₂` | the hyperbolic plane `ℍ` | `P¹(ℝ)`; the cusps `ℚ ∪ {∞}` | `X₀(p)`, tiled by `2(p + 1)` triangles `(2, 3, ∞)` | elliptic points of orders 2 and 3 |
| `ℓ ≠ p`, on `GL₂` | the `(ℓ + 1)`-regular Bruhat–Tits tree | `P¹(ℚ_ℓ)`, the ends of the tree | the `ℓ`-isogeny graph: `h` vertices, adjacency `B(ℓ)`, a finite quotient of the tree | vertices with stabiliser of order 2 and 3 |
| `p`, on `B` | `B_p` is a division algebra; there is no tree | none | the mirror: `B(p)` is an involution | the doubled cells are its fixed points |
| `∞`, on `B` | Hamilton's quaternions; compact | none | the Voronoi cells, with finite symmetry groups `O_i^×` | `|O_i^×| = 4, 6` |

- **At each prime `ℓ ≠ p` (asserted).**
  - `B(ℓ)` has non-negative integer entries and every row sums to `ℓ + 1`. It is self-adjoint for the weights `1/w`.
  - Every eigenvalue other than `ℓ + 1` satisfies `λ² ≤ 4ℓ`, checked exactly by Sturm sequences, so the graph is
    **Ramanujan**. Pizer (1990) proved this from Eichler–Shimura and the Hasse bound.
  - The eigenvalues are the `a_ℓ(E)`.
  - The finite graph has spectrum inside that of the infinite tree, `[−2√ℓ, 2√ℓ]` (Kesten 1959): the finite tiling
    vibrates only at frequencies the infinite one allows.
- **At `p` (asserted).** `B(p)` is the mirror permutation (§8).
- **The same corner weights at every place.** The stabilisers of orders 2 and 3 are the corners of the triangle at
  `∞` and the special vertices of the tree quotient at each `ℓ`. On the tree quotient the vertex `i` carries weight
  `1/w_i`, and these weights sum to the mass `(p − 1)/12`. Serre's Euler characteristic of the quotient is a multiple
  of it (`docs/CORNERS-MAP.md` F2, where the constant is still to be checked against Serre). On `X₀(p)` the same
  weights `½` and `⅓` enter the genus as corner defects (1.324).
- **All places at once.** The configurations are the double cosets `B^×\B̂^×/Ô^×`. Each curve of conductor `p` is one
  automorphic form seen at every place (Jacquet–Langlands):
  - its `a_ℓ` is a vibration of the tree at `ℓ`;
  - its root number is its parity under the mirror at `p`;
  - at `∞` it is a weight-two form on the triangles.
- **The two points at infinity of `X₀(p)`.**
  - `X₀(p)` has two cusps, `0` and `∞`.
  - The divisor `(0) − (∞)` has order `n = num((p − 1)/12)` in `J₀(p)` and generates `J₀(p)(ℚ)_tors`. Ogg conjectured
    this in 1974 and Mazur proved it in 1977.
  - For an optimal curve `E` of conductor `p`, the dual of the parametrisation embeds `E(ℚ)_tors` into this group.
  - So the torsion of §4 is carried by the difference of the two points at infinity. Cusp forms vanish at the cusps,
    so of the whole ensemble only the equilibrium, the Eisenstein series, is visible from them.
- **The tower of levels at the real place.** The other meaning of "level" is the level `N` of the triangle group
  `(2, 3, N)`. Here `1/2 + 1/3 + 1/N` is compared with 1:
  - `N = 3, 4, 5`: the tiling is spherical and finite (tetrahedron, octahedron, icosahedron).
  - `N = 6`: it is flat. `{3, 6}` is the hexagonal tiling, whose lattice is `ℤ[ρ]`, the hexagonal corner. `X(6)` is
    a torus, and the order-3 stabiliser over `ρ` fixes a point, so its `j` is 0.
  - `N ≥ 7`: it is hyperbolic (Klein's quartic at 7).
  - `N = ∞`: one vertex goes to infinity, giving the cusp of the modular triangle.

  The corner lattices are exactly the flat tilings between the finite and the infinite ones: `{3, 6}` for `ℤ[ρ]`, and
  `{4, 4}` for `ℤ[i]`. Lean (1.331): `platonic_maps`, `euler_regularMap_Gamma` for
  `N = 3, …, 7`.
