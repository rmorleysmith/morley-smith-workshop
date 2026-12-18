# The corners: key facts and links (17 Dec 2026)

This file is the fixed reference for the corners programme. For each fact it gives:
- the statement;
- its status;
- where it lives in the corpus;
- the classical result it reaches.

The argument is in `docs/CORNERS-PROGRAMME.md` and the survey of earlier material is in `docs/CORNERS-MAP.md`. The
entries are STRUCTURES 1.324–1.362, and the physics parallels are `docs/PHYSICS-LINKS.md` §C.

**Status tags**

| Tag | Meaning |
|---|---|
| `[Lean]` | A theorem on this branch, printing only the standard axioms. |
| `[Lean, lane]` or `[Lean, branch]` | On a lane branch, awaiting review and merge. |
| `[script]` | Exact and asserted. |
| `[classical]` | A published theorem, recalled with its source. |
| `[reading]` | An interpretation. |

## The object

Fix a prime `p`, and let `B` be the quaternion algebra over `ℚ` ramified at `p` and `∞`.

- **Configurations.** The configurations are the `h` classes of maximal orders `O_1, …, O_h`.
- **Each is a polytope.** Each `O_i`, with the trace form, is a four-dimensional lattice. Its Voronoi cell is a
  4-polytope of volume `p`.
- **Symmetry.** Each has the finite symmetry group `O_i^×`, of order `2w_i`, with `w_i ∈ {1, 2, 3}`.
- **Deuring.** The configurations are the supersingular elliptic curves over `𝔽̄_p`, with `O_i = End(E_i)`.
- **The corners.** These are the classes with `w = 2` and `w = 3`: the reductions of `E_i` (`j = 1728`) and `E_ρ`
  (`j = 0`), which are the square and hexagonal corners of the modular triangle.
- **The curves.** Every elliptic curve of conductor `p` is a vibration mode of this ensemble.
- **The link to BSD.** Through Gross's formula and Tate's form of BSD, the mode's amplitudes at the corners are
  central `L`-values.

## Key facts

### Part I: the triangle and its integers

**K1. The modular triangle.**
- `SL₂(ℤ)\ℍ` is two copies of the triangle with angles `π/2`, `π/3` and `0`, at `i`, `ρ` and `∞`. Each copy has area
  `π/6`.
- `X₀(p)` is tiled by `2(p + 1)` such triangles.
- Status:
  - `[Lean]` `covolume_map_sl2zToPSL2R` and `gaussBonnet_map_sl2zToPSL2R` (`Corners/Integers/GenusCorners`; 1.331);
  - `[script]` VOLUMES §12.
- Classical: Gauss–Bonnet; Klein.

**K2. Integers are area plus corners.**
- The genus is `g(X₀(p)) = (p + 1)/12 − ε₂/4 − ε₃/3`.
- The class number is `h = (p − 1)/12 + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)] = g + 1`.
- Status:
  - `[Lean]` `genus_X0_prime`;
  - `[Lean]` `ClassList.card_leftClass_eq_mass_add_defect`, which gives `h = mass + Σ(1 − 1/w_i)` at every prime;
  - `[Lean]` `corners11` … `corners197` at the 13 levels (1.331);
  - `[script]` 1.324, `polyhedral_corners.py`.
- Classical: Eichler's class-number formula; Deuring; Hurwitz.

**K3. The Platonic levels.**
- `(2, 3, N)` maps onto `PSL₂(ℤ/N)`, which is `A₄`, `S₄` and `A₅` for `N = 3, 4, 5`.
- The 24 Hurwitz units are `SL₂(𝔽₃)`.
- Status: `[Lean]` `trianglePSLThree`/`Four`/`Five`, `hurwitzUnitsEquivSL3`, `platonic_maps` (1.331).
- Classical: Klein (1878–1884).

**K4. `j` and the Monster.**
- `j = θ_{E₈}³/Δ`, with `j(i) = 1728` and `j(ρ) = 0`.
- `196884 = 1 + 196883`.
- Ogg's primes, where `X₀(p)/w_p` has genus 0, are the primes dividing the order of the Monster.
- Status: `[script]` VOLUMES §12.6.
- Classical: Ogg (1974); Conway–Norton (1979); Borcherds (1992).

**K5. Four curves at the corners.**
- `E × 0`, `0 × E`, `Δ` and `Γ` span `NS(E × E)` over `ℤ`.
- The Gram determinants are `−4` and `−3`, and `T(E_i × E_i) = ⟨2⟩²`, `T(E_ρ × E_ρ) = A₂`.
- The fourth curve is the graph of an automorphism exactly when `D ∈ {−3, −4}`.
- Status: `[Lean]` `fourCurves_at_corners`, `integralHodgeConjectureFor_ERhoERho`, `exists_aut_graph_basis_iff`
  and `shiodaMitani` (`Corners/FourCurves/`; merged, 1.330). Self-products carry `Q²`, not `Q`.
- Classical: Shioda–Mitani (1974); Nikulin.

### Part II: the ensemble

**K6. Equal volume, and kissing number = symmetry.**
- `det O_i = p²` for every `i`.
- `kiss(O_i) = |O_i^×| ∈ {2, 4, 6}`.
- `Σ 1/kiss = (p − 1)/24`.
- The Hurwitz order is the 24-cell, with `|Aut| = 1152`.
- Status:
  - `[script]` 1.328;
  - `[Lean]` `ClassList.card_units` and the mass formula at the `MassFormula` levels.
- Classical: Eichler's mass formula; Voronoi (1908).

**K7. Equilibrium.**
- The `1/w`-weighted average of all theta series `θ_ij` is the weight-two Eisenstein series.
- Equivalently, the constant vector is an eigenvector of every Brandt matrix, with eigenvalue `σ_p(m)`.
- Status:
  - `[Lean]` `ClassList.row_sum` (row 0);
  - `[script]` all rows, 13 levels, `q^120` (1.327).
- Classical: Siegel–Weil; Eichler.

**K8. Fluctuations.**
- The curves of conductor `p` are the cusp eigenvectors `ψ_E`.
- Each has mean zero: `Σ ψ_E(i)/w_i = 0`.
- Status: `[script]` 1.327; `[Lean]` mean zero for every non-equilibrium eigenvector, in general
  (`sum_div_eq_zero_of_eigen`), and the fluctuation-hyperplane trace at 13 levels (1.334).
- Classical: Eichler's basis problem; Jacquet–Langlands.

**K9. The partition function counts shapes.**
- `tr B(m) = (p − 1)/12·[m = □] + ½ Σ_{s² < 4m} H_p(4m − s²)`.
- `H_p` counts CM shapes weighted by `1/|Aut|`, which is `½` and `⅓` at the corners.
- Status: `[script]` 4540 identities (1.327); `[Lean]` at 13 levels for every `m ≤ 120` prime to `p`
  (`trace_brandt{p}`, 1.334).
- Classical: Eichler (1955); Eichler–Selberg; Hurwitz.

**K10. Torsion is the precision of a mode.**
- `ψ_E` is congruent to a constant vector modulo exactly `#E(ℚ)_tors`.
- `#E(ℚ)_tors` divides `num((p − 1)/12)`.
- Status: `[script]` 13 curves and 87 classes (1.327; first seen in 1.318); `[Lean]` at 11, 17, 19, 73, 89 and 113
  (`torsion_precision{p}`, 1.334). `[Lean, branch]` The same modulus is exact on all degree-zero
  pairings and all positive-index Hecke coefficients (1.355).
- Classical: Mazur (1977), the Eisenstein ideal.

**K11. The two points at infinity carry the torsion.**
- `(0) − (∞)` on `X₀(p)` has order `num((p − 1)/12)` and generates `J₀(p)(ℚ)_tors`.
- For an optimal `E`, `E(ℚ)_tors` embeds in it.
- Status: `[classical]`. CORNERS-PROGRAMME §9.
- Classical: Ogg (1974), conjectured; Mazur (1977), proved.

### Part III: the polytopes and the mirror

**K12. Doubled symmetry.**
- `|Aut(O_i)|` is either `|O_i^×|²` or `2|O_i^×|²`.
- The doubled cells number `ν/2`, the `𝔽_p`-rational supersingular `j`.
- `genus(X₀(p)⁺) = (h − #doubled)/2`, and at Ogg's primes every cell is doubled.
- Status: `[script]` 1.328.
- Classical: Deuring; Fricke; Ogg.

**K13. The mirror is the Hecke operator at `p`, and its parity is the root number.**
- The undoubled cells pair off by isometry (`j ↔ j^p`).
- `B(p)` is the permutation matrix of this pairing.
- `ψ_E` is even under it when the root number is `+1` and odd when it is `−1`. Odd modes vanish on every doubled cell,
  the corners included.
- Status: `[script]` 13 levels, 14 curves (1.328, 1.329).
- Classical: Gross (1987) §2; `a_p = −w_p = ε` at prime level.

**K14. At every other prime, a Ramanujan graph.**
- For `ℓ ≠ p`, `B(ℓ)` is the adjacency matrix of the `ℓ`-isogeny graph, a finite quotient of the `(ℓ + 1)`-regular
  tree.
- Its other eigenvalues `a_ℓ(E)` satisfy `a_ℓ² ≤ 4ℓ`.
- Status: `[script]` exact Sturm checks, 13 levels, `ℓ ≤ 13` (1.329).
- Classical: Pizer (1990); Eichler–Shimura; Hasse; Kesten (1959) for the tree's spectrum.

### Part IV: the link to BSD

**K15. The corners decide the twists by −3 and −4.**
- Gross's formula: `L(E, 1)·L(E ⊗ χ_D, 1) = c_D·⟨ψ_E, e_D⟩²`.
- At an inert corner, `e_D` is the corner class.
- At a split corner, the elliptic point of `X₀(p)` is a Heegner point.
- Status:
  - `[Lean]` `grossProp64_neg_three` and `grossProp64_neg_four` (`GrossPrime/SmallD`), and the Heegner points on
    `X₀(37)` (1.211);
  - `[script]` 12 inert and 58 split cases (1.324);
  - `[Lean]` the inert corner rule in general, with seven instances, and weak BSD for `11a3 ⊗ χ₋₃` (conductor 99)
    from the hexagonal corner of level 11, with no named hypotheses (1.332).
- Classical: Gross (1987); Gross–Zagier (1986); Waldspurger (1981).

**K16. Both sides are volumes.**
- The lattice side is a Tamagawa number (Siegel; Weil).
- The BSD side is a Tamagawa number (Bloch 1980; Bloch–Kato 1990).
- The conjecture of 1.251 requires a datum for every curve. Given a datum, matching it is equivalent to
  BSD together with finiteness of `Ш` (`matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha`).
- Status: `[Lean]` `GrossZagier/SiegelMetaplecticBSD`; `[reading]` the bridge is Waldspurger's theorem.

**K17. The rank-zero BSD prediction for `Ш` involves a squared amplitude.**
- For inert `D` with `t_D ≠ 0`, Gross's formula and rank-zero BSD predict that
  `#Ш(E^D)·∏c/#tors²` is a fixed multiple of `t_D²/√|D|·Ω(E^D)^{−1}`.
- At 11, `D = −3` and `D = −67` both land on the hexagonal class. The amplitudes are `−2` and `−6`, and the predicted orders of
  `Ш` are `1` and `9 = w_c²` (1.335).
- Status: `[Lean]` both Gross formulas; `[Lean]` for `E₉₉ = 11a3 ⊗ χ₋₃`, `L/Ω = m₁₁(−3)²/4 = 1` with no hypotheses
  (1.338); `[Lean]` `L(f₁₁ ⊗ χ₋₆₇, 1) = 9·Ω` and, at 11, `4|u|·L(f ⊗ χ_D, 1) = Ω(E^D)·m(D)²` for every `D` (1.340);
  `[script]` `#Ш_an·∏c/#tors² = κ_E t_D² λ(D)` at the 2949 nonvanishing pairs in the 3503-row table (1.340).
  `[Lean]` at 11a1 for odd inert `D` with `m₁₁(D) ≠ 0`, BSD with finite `Ш` is equivalent to rank zero,
  finite `Ш` and `#Ш·∏c/#tors² = m₁₁(D)²/4`. Given a datum, it matches Tate's exactly then.
  Also, at a hexagonal corner the quotient is `(3h(D)/u)²` (1.343).
  At 17 and 19 the same equivalence holds, with `8π²⟨f, f⟩ = ΩΩ⁻` proved; at `17a1 ⊗ χ₋₆₄₃` the value is
  `81 = (w_c·h)²` (1.347). `[Lean]` The same equivalence at 67, 73, 89, 109 and 113, with Petersson identities
  proved by certified lattice index and 49 unconditional instances (1.352).
  `[Lean, branch]` The seven comparisons at 17–113 now use T022 for Gross’s Proposition 6.4, including
  the case `D = 4m` with `m` odd at 17 and 19. See [the precise hypotheses](INERT-TWISTS.md#4-the-precise-remaining-bsd-statement).

**K18. The rank ladder.**
- The rule `ord L(f ⊗ χ_D, 1) = π_D + 2·[t_D = 0]` uses the relevant Gross or Gross–Zagier input and,
  when the amplitude vanishes, a nonvanishing certificate for the next permitted derivative. The parity bit `π_D` records where the CM points of discriminant `D` live:
  in the configurations at `N` when `N` is inert (Eichler's count `2h(D)`, `π_D = 0`), or on `X₀(N)` as Heegner points
  when `N` splits (quaternion embedding count `0`, `π_D = 1`). The amplitude is a lattice sum (inert) or a Heegner point (split).
- Status: `[Lean]` the rule and rungs 0–2 (1.337); the parity bit as `e(D) = 0` at nine levels, and
  `rank (37b1 ⊗ χ₋₁₃₉)(ℚ) = 3` unconditionally (1.342); rung 1 at `11a1 ⊗ χ₋₁₉`, `χ₋₄₃` with no hypotheses, and the
  three `−139` Heegner points on one line, their trace zero with no hypothesis, so `ord = 3` rests on Gross–Zagier
  alone, and rank `≥ 4` with `t_D = 0` at `17a1 ⊗ χ₋₃₀₁₉₉` (1.346, 1.351);
  `[script]` ranks 4 and 5 in the families, so the next jumps are `2 → 4` and `3 → 5`; each rung of 2 is two Kolyvagin
  primes deeper, and the derived amplitudes `λ(c₁c₂)` mod 3 separate rank 4 from rank 2 (1.349); `[Lean]` the derivative series
  for every rung, with the second vanishing open; `[reading]` rungs beyond 3 by depth
  (`docs/RANK-LADDER.md`).

**K19. Convex hulls.**
- The units' hull is the corner polygon (segment, square, hexagon; the 24-cell at `p = 2`).
- The Newton polygon of `x² − a_ℓ x + ℓ` has one slope exactly when `E mod ℓ` is a configuration at level `ℓ`. At
  its own level, `E` meets the configurations through `ψ_E`, not by reduction.
- `e(D)` moves inside a simplex toward the equilibrium (Duke).
- The Mordell–Weil lattice's Voronoi cell has dimension `r` and volume `√Reg`.
- Status: `[script]` 1.336 (`docs/CONVEX-HULLS.md`); `docs/RANK-LADDER.md` §5. `[Lean]` 1.339: central vanishing is
  equilibrium of `e(D)` at 11, 17, 19 and 37, the hyperplanes at 67–113, the unit polygons, and the 24-cell's cube
  vertex figure. `[Lean]` 1.345, 1.350: at 43–113 the equilibrium is the meet of every newform's hyperplane, and every
  orbit's theta series is a proved newform.

**K20. The class number constrains the amplitude.**
- For inert negative fundamental D, write U for the full number of quadratic units. If
  `wᵢ ψᵢ ≡ c (mod m)` for all i, then `U t_D ≡ 4 c h(D) (mod 4m)`. A unit residue c
  forces `m ∣ h(D)` whenever the amplitude vanishes.
- Status on the review branch: `[Lean, branch]` 1.354. At 17, 73, 89 and 113 the modulus
  is even, so every inert prime discriminant has analytic order zero by genus theory.
  See [the proof and scope](INERT-TWISTS.md), including the arithmetic obligations in K17.

**K21. The same inertness condition gives the two rank statements.**
- At 17a1, 73a1, 89b1 and 113a1, twist by −q for q prime, q ≡ 3 modulo 4 and (p/q) = −1.
  The odd class number gives nonvanishing, and the local quartics give rank zero and Ш[2] trivial.
- The isogeny and its dual have composite [2]. Their rational image indices multiply to 4 · 2ʳ.
  At the inert prime the Rankin–Selberg ideal counts satisfy r_K(p²m) = r_K(m).
- Status on this branch is `[Lean, branch]` 1.356. Infinitely many prime twists satisfy weak BSD
  at all four levels simultaneously. [Derivation and remaining equality](PRIME-TWIST-FAMILIES.md).

**K22. The finite factors cancel in the four prime-twist families.**
- Under K21, #W(ℚ) = 2 and c_p = c_q = 2. All other local factors are one. The amplitude
  A is 2 modulo 4. Strong BSD is equivalent to #Ш = (A/2)², including finiteness.
- Put m = vℓ(|A/2|). At every odd prime the exact test is #Sel_{ℓ^(2m+1)} = ℓ^(2m).
  The upper divisibilities alone imply finiteness. These divisibilities remain open in general.
- Status on this branch is `[Lean, branch]` 1.357–1.358. [Proof and hypotheses](ODD-SELMER.md).

**K23. The graph lattice sees the target's two-torsion.**
- The span M of the Gaussian conjugate graphs has index two in the plane with basis H and classD4.
  The two classes coincide in the ambient reduction and form a basis in M/2M. They correspond
  equivariantly to the two points with x = D(u ± 8i). Their sum is the rational point (0,0).
- Status on this branch is `[Lean, branch]` 1.359. See [the comparison](ODD-SELMER.md#4-what-the-gaussian-graphs-detect).

**K24. The nodal index scales with ramification.**
- At Iₙ the index is n or gcd(2,n). Over a quadratic field it divides en with e = 1 or 2,
  and continues to divide en over the unramified tower. This supplies the local condition
  at p for all odd moduli when n is a power of two, including nonsplit reduction.
- Status on this branch is `[Lean, branch]` 1.360. [All finite places](NODES-AND-SCALING.md#2-an-all-places-statement).

**K25. A common progression preserves three coefficient calculations.**
- For any divisor t of 60, τ(r²m) ≡ τ(m) modulo t for all m iff the prime r is −1 modulo t.
  Taking r ≡ −1 modulo 60qM also preserves the ideal counts at −q and the base coefficients
  modulo torsion at the six levels dividing M. The prescribed primes split at −r.
- Status on this branch is `[Lean, branch]` 1.361–1.362. [Proof and scope](NODES-AND-SCALING.md).

**K26. The Heegner trace repeats over every interval of conductors.**
- Twist the original point at qf, trace down to f, then apply the Legendre sign of f.
  Removing any set of fresh Kolyvagin primes multiplies the lower point by the product
  of their twisted Frobenius traces. At level pᵐ each removed prime contributes at
  least m powers of p. The trace to K is a single integral genus-character sum.
- Status on this branch is `[Lean, branch]` 1.363–1.365. [Point construction and open inputs](HEEGNER-TWISTS.md).

**K27. The conductor sign cancels the root sign under Frobenius.**
- At every depth, each conjugate reduces after doubling to Frobenius of the
  corresponding lower conjugate after doubling. The same multiplier works
  at every odd descent prime. K30 supplies conjugation. Trace divisibility remains open.
- Status on this branch is `[Lean, branch]` 1.366. [Conductor square](FROBENIUS-TWISTS.md).

**K28. The sign survives in the gaps of the point-count matrix.**
- Twisting preserves the proper class of the Frobenius degree pencil and the
  characteristic polynomial of every finite sample of the point-count matrix.
  A negative twist sign is visible at gap one exactly when the trace is nonzero.
- Status on this branch is `[Lean, branch]` 1.367. [Pencil and reversal](FROBENIUS-TWISTS.md#4-what-the-pencil-remembers).

**K29. The same odd Selmer tests decide metaplectic matching.**
- At the four inert prime twists the analytic datum is constructed given
  the rank-zero tower witness at the twisted level. For any datum the
  matching condition is equivalent to the exact odd Selmer orders.
- Status on this branch is `[Lean, branch]` 1.368. [Realization and matching](FROBENIUS-TWISTS.md#3-the-siegelmetaplectic-bsd-conjecture).

**K30. Two root signs cancel, preserving the Fricke sign.**
- The singular modulus of class a is real exactly when a² = 1. Conjugation
  and the Artin translate of the opposite level prime both negate √(−q).
  All five point relations hold for the doubled system. One auxiliary field
  works across the four levels for the common progression.
- Status on this branch is `[Lean, branch]` 1.369–1.370. [Reflection and signs](CONJUGATION-TWISTS.md).

**K31. Coordinates of traces from different fields can be combined.**
- For every nonzero integer b in the subgroup they generate, Ш is finite
  and #Ш divides b². An infinite-order trace suffices for finiteness.
  K35 now supplies such coordinates in the four families.
- Status on this branch is `[Lean, branch, conditional]` 1.371. [Integral test](CONJUGATION-TWISTS.md#3-the-arithmetic-test-on-bottom-traces).

**K32. A nonzero quaternary coefficient forces survival in all higher genera.**
- Fourier uniqueness and the Siegel boundary limit work for any finite
  rational combination of positive even quaternary lattices. The level-eleven
  Yoshida sum survives in all genera from two upwards.
- Status on this branch is `[Lean, branch]` 1.372. [Arithmetic criterion](CONJUGATION-TWISTS.md#4-a-criterion-in-all-genera).

**K33. The normalized trace heights generate the square of the coordinate subgroup.**
- If the coordinates generate dℤ, the heights divided by their respective
  regulators generate d²ℤ. For the four families the central ratio is
  (A/2)². Strong BSD implies each bottom point is divisible by A/2 over
  its own field. In the opposite direction, generating the central ratio
  up to a power of four suffices for the upper bound.
- Status on this branch is `[Lean, branch]` 1.373–1.374. [Comparison and remaining tests](HEIGHT-TWISTS.md).

**K34. The η² character of the sign-changing shear reads the trace modulo 12.**
- Among lower unipotent shears the degree pencils determine the parameter.
  The forward and reverse phases coincide precisely for traces divisible by six.
- Status on this branch is `[Lean, branch]` 1.375. [The selected shear](HEIGHT-TWISTS.md#4-what-a-change-of-coordinates-remembers).

**K35. The Fricke translation forces nonvanishing in the four families.**
- Choose q inert in the auxiliary field, of odd class number h. The half
  trace on E changes by h·#E(𝔽q)/2 times the rational cusp point under
  conjugation. This point has order two. An infinite-order trace results,
  with normalized height 4b² for odd b. The rational Ш is finite of order
  dividing b². All four traces can use the same auxiliary field.
- Status on this branch is `[Lean, branch]` 1.376–1.378. [The nonvanishing proof](NONVANISHING-TWISTS.md).

**K36. One odd Selmer level captures the entire rational Ш.**
- For b as in K35, every odd multiple of b² gives a Selmer group isomorphic
  to Ш. Strong BSD is equivalent to the order at b² being (A/2)².
  The order evaluation remains open. One factor of four suffices in K33.
- Status on this branch is `[Lean, branch]` 1.379. [The single-level test](NONVANISHING-TWISTS.md#5-what-remains-for-strong-bsd).

**K37. Every last coset recovers the parent after minimum-shell normalization.**
- In every genus there is one point where all components are nonzero.
  For A₂ the two nonzero labels separate at third order in the first
  joint shell. Fixing one sign yields independent Gram coefficient vectors.
- Status on this branch is `[Lean, branch]` 1.380–1.381. [The shifted boundary](THETA-BOUNDARY.md).

**K38. The Sha exponent divides the integral trace coordinates.**
- In K36 every odd multiple of |b| already suffices. The exponent divides
  the trace point and each of its successive halves in the auxiliary field.
- Status on this branch is `[Lean, branch]` 1.382. [The linear level](ODD-TRACES.md).

**K39. One place detects both classes.**
- A point and a rational odd prime-power Selmer class have opposite
  conjugation signs in torsion cohomology over K. A single inert place
  preserves the order of the restricted class and all point divisibilities
  through the chosen depth. With the lower Selmer bound at |A/2|, testing
  the trace inclusion reduces to local nondivision by p after normalization.
- Status on this branch is `[Lean, branch]` 1.383–1.384. [The two tests](ODD-TRACES.md#1-the-two-remaining-tests).

**K40. Two distinct rotations square to negation.**
- Sharpness in the primary order bound gives a choice of paired cyclic
  coordinates. Every nonzero element then has period four under rotation.
  Independently, the two A₂ projections start at degrees three and five.
  A comparison of the actions remains open.
- Status on this branch is `[Lean, branch]` 1.385. [The two projections](THETA-BOUNDARY.md#4-the-two-odd-residue-classes).

**K41. One suitable derivative gives two factors in the Selmer order.**
- Full order of a Kolyvagin class at any finite index is detected by
  nondivision of the derivative point by p in its own field. For a
  singleton at depth m+1, add nondivision of the trace by p^(m+1)
  and vanishing of p times the localization at its own prime.
  Reciprocity then gives a second class and the lower factor p^(2m).
- Status on this branch is `[Lean, branch]` 1.386–1.387. [The proof](DERIVATIVE-LOWER.md).

**K42. The first derivative constrains the exponent.**
- The singleton criterion at all primes of B = A/2 forces |B| to divide
  the exponent of Ш. With 2B in the trace lattice this gives equality.
  Several shorter pairs could give the predicted order without satisfying
  this condition. Existence of suitable derivatives remains open.
- Status on this branch is `[Lean, branch]` 1.388. [The restriction](DERIVATIVE-LOWER.md#4-why-higher-indices-matter).

**K43. A derivative step splits off a pair inside the previous kernel.**
- At an even index take two odd extensions satisfying the order and
  localization conditions of `PairChain.step`. For a positive increase
  d the two new primes give a factor p^(2d). Equality splits off
  (ℤ/p^d)² with the next localization kernel as complement.
- Status on this branch is `[Lean, branch]` 1.389–1.390.
  [The kernel calculation](DERIVATIVE-KERNELS.md#1-the-recursion).

**K44. A terminal primitive derivative and a trivial joint kernel.**
- A chain from the empty index gives the exact primary order. At its
  terminal support the rational Selmer classes are jointly detected.
  A uniform sufficient rule prescribes maximizing extensions and full
  local order bounds. K45 discharges the latter.
- Status on this branch is `[Lean, branch]` 1.391–1.392.
  [The remaining arithmetic](DERIVATIVE-KERNELS.md#3-what-is-still-required).

**K45. The first inertia moment gives exact local orders.**
- At a support prime, the parent local order, child singular order and
  child full local order agree, at every depth. Divisibility of the
  bottom trace supplies the local singleton test.
- Status on this branch is `[Lean, branch]` 1.393–1.394.
  [The local order identity](DERIVATIVE-KERNELS.md#the-local-order-identity).

**K46. A largest positive increase repeats.**
- Under the local descent hypotheses, at a maximal even index of positive
  order exponent any one-prime increase by $d$ contributes $p^{2d}$ to the
  current kernel order. A largest strict increase repeats outside any
  finite set. A starting increase is still required.
- Status on this branch is `[Lean, branch]` 1.395.
  [One increase](DERIVATIVE-KERNELS.md#one-increase-and-its-repetitions).

**K47. A global derivative exchange.**
- Comparing a positive even maximum with any target at the next odd
  size gives a child matching or exceeding its order, or a two-way
  swap. The best child order cannot decrease along a detected swap.
- Status on this branch is `[Lean, branch]` 1.396.
  [Comparing unrelated supports](GLOBAL-EXCHANGE.md#2-comparing-unrelated-supports).

**K48. Two Selmer tests for a missed maximum.**
- Missing the next even peak forces order-p negative classes Selmer
  away from the old primes. At a strict rise, missing is equivalent
  to joint detection on every bounded family of scaled fixed classes.
- Status on this branch is `[Lean, branch]` 1.397.
  [The tests](GLOBAL-EXCHANGE.md#3-tests-for-reaching-the-next-even-maximum).

**K49. Primitive derivatives propagate indefinitely at fixed depth.**
- Given an initial primitive point, each stage adds a fresh prime with
  full local order. Starting from the empty support before primitivity
  requires additional arithmetic.
- Status on this branch is `[Lean, branch]` 1.398.
  [Propagation](GLOBAL-EXCHANGE.md#4-propagation-through-the-tower).

**K50. The two intermediate kernels have the same size.**
- On a sharp maximizing walk each size is the geometric mean of the
  two even kernel sizes. The odd derivative peak equals the upper even peak.
- Status on this branch is `[Lean, branch]` 1.399.
  [Midpoint laws](GLOBAL-EXCHANGE.md#1-two-different-midpoint-laws).

**K51. A jump can be transported to an earlier subset.**
- An odd jump cannot exceed the singleton gain. On a maximizing walk,
  the gains are nonincreasing. At positive depth m a primitive support
  of size 2m−1 suffices under the walk hypotheses.
- Status on this branch is `[Lean, branch]` 1.400.
  [The gain sequence](DERIVATIVE-RECORDS.md#2-the-shape-of-a-maximizing-walk).

**K52. A square divisor on either sign.**
- A strict record with a nonzero smaller derivative of opposite sign
  gives two crossed witnesses. At trace valuation one, a primitive
  derivative gives the exact rational count or a negative obstruction.
- Status on this branch is `[Lean, branch]` 1.401.
  [The signed comparison](DERIVATIVE-RECORDS.md#3-two-witnesses-from-one-record).

**K53. Log-convexity and the arithmetic–harmonic iteration.**
- On a sharp maximizing walk the even kernel sizes are log-convex.
  Iteration from the endpoints of one pair converges to the intermediate size.
- Status on this branch is `[Lean, branch]` 1.402.
  [The mean iteration](DERIVATIVE-RECORDS.md#4-the-arithmeticharmonic-iteration).

**K54. Singletons determine the rational primary exponent.**
- At exact trace depth m, a singleton order bound of p^(k+1) for every
  auxiliary prime is equivalent to annihilation of rational primary Ш
  by p^k under the family hypotheses. At positive m one primary element
  of order p^m suffices for the full paired count.
- Status on this branch is `[Lean, branch]` 1.404.
  [The rational exponent](SILENT-DERIVATIVES.md#1-the-rational-exponent).

**K55. Where an exceptional even derivative can occur.**
- At valuation one under the negative bound, a primitive witness with
  trivial rational primary Ш contains at least two primes where every
  K-point has zero local Kummer class modulo p². Detecting a K-point
  at all but at most one witness prime forces the paired count.
- Status on this branch is `[Lean, branch]` 1.405.
  [Local test](SILENT-DERIVATIVES.md#4-a-finite-local-test-at-valuation-one).

**K56. The next gain measures a strict Selmer exponent.**
- At any nonzero maximizing support, the largest one-prime gain equals
  the order exponent of the opposite strict Selmer group. The same
  gain occurs outside every finite list.
- Status on this branch is `[Lean, branch]` 1.406.
  [Strict gain](NEGATIVE-SELMER.md#2-repetition-at-every-maximizing-support).

**K57. The negative layer has size p or p³ at trace valuation one.**
- Under the local and source hypotheses, given a primitive pair with
  one prime detecting the bottom, the two singleton orders decide
  which case occurs and give the rational primary count.
- Status on this branch is `[Lean, branch]` 1.407.
  [The pair decision](NEGATIVE-SELMER.md#1-the-decision-on-one-pair).

**K58. A maximum gives two coordinates of the full strict exponent.**
- At either sign, two fresh primes can remove exactly two cyclic
  factors of order p^d from the opposite strict group. The enlarged
  strict group is the remaining summand.
- Status on this branch is `[Lean, branch]` 1.409.
  [Two coordinates](WALK-SIZE.md#why-there-are-two-coordinates).

**K59. A finite maximizing walk measures even a shortfall.**
- At exact trace depth m under the source and local hypotheses,
  given m maximizing pair steps from the empty support, the rational
  primary order is p^(2(a_m−1)). Equality with p^(2m) is equivalent
  to primitivity at the endpoint. Producing the walk remains open.
- Status on this branch is `[Lean, branch]` 1.410.
  [Finite walk formula](WALK-SIZE.md).

**K60. One maximizing walk controls every branch at earlier sizes.**
- At fixed modulus and exact trace depth, success for N pairs from
  the empty support forces the same gains for every maximizing even
  support of size below 2N. Each failing size costs at least two
  powers of p in the rational count.
- Status on this branch is `[Lean, branch]` 1.412–1.413.
  [Propagation and counting](PEAK-PROPAGATION.md).

**K61. The first pair decides the tower under a quadratic lower bound.**
- With a trace witness at depth m+1 and the quadratic lower bound
  in (K), every maximizer extends to the adjacent peak. The pair
  condition at all sizes is then equivalent to equality of the first
  two peaks, the negative residual line and the predicted rational count.
- Status on this branch is `[Lean, branch]` 1.414–1.415.
  [Quadratic test](PEAK-PROPAGATION.md#1-what-the-first-two-sizes-decide).

**K62. Adjacent attainment counts both signs.**
- At exact trace depth m and even size 2n at least 2m, the quadratic
  Ш layer order equals p raised to twice the peak gain from the
  bottom exactly when every earlier maximizer reaches the next peak.
  Even one unit of slack in this lower bound forces equality.
- Status on this branch is `[Lean, branch]` 1.416.
  [Quadratic count](QUADRATIC-LOWER.md#1-the-sharp-count).

**K63. A primitive pair and one local test suffice over K.**
- At any depth a nonzero localization of a singleton at either site
  suffices. A nonzero rational residual class with the two conditions
  relaxed also works. The negative residual test is separate.
- Status on this branch is `[Lean, branch]` 1.417–1.418.
  [Visibility](QUADRATIC-LOWER.md#3-a-test-requiring-no-global-maximum).

**K64. The residual Tate plane has two null directions.**
- At an admissible prime of good reduction the self-pairing is 2ab
  in coordinates with Kummer axis b = 0. If ordinary rational
  Selmer vanishes, the relaxed image is zero or the entire other
  axis. The one-site comparison holds at infinitely many primes in
  each of the four twist families for every odd p.
- Status on this branch is `[Lean, branch]` 1.419–1.420.
  [The two axes](RESIDUAL-DUALITY.md#1-the-plane-and-its-two-axes).

**K65. Witnessed auxiliary primes contribute an exact factor.**
- With trivial ordinary Selmer, removing n individually witnessed
  local conditions multiplies the count by pⁿ. For a primitive pair
  at exact depth m, more than pⁿ classes after also relaxing the
  pair force the quadratic count p²ᵐ. The latter implication has no
  hypothesis on ordinary Selmer.
- Status on this branch is `[Lean, branch]` 1.421.
  [Return to the pair](RESIDUAL-DUALITY.md#4-returning-to-the-derivative-pair).

**K66. Two auxiliary primes cancel in the ray class group.**
- With the source and nondivisibility hypotheses of the
  [ray construction](RAY-PAIR.md), every prescribed admissible prime
  has a degree-one lift w. Two fresh primes r, s above individually
  witnessed rational sites satisfy [r][s] = [w]² in the chosen ray
  group. The divisor 2w − r − s gives a relaxed elliptic class over
  the auxiliary field with exactly those three local exceptions.
  For the transfer to the rational group see K68.
- Status on this branch is `[Lean, branch]` 1.422–1.423.

**K67. The two null directions form a tetrahedral edge at three.**
- The rotation swapping those endpoints lifts to J with J² = −I.
  For a rational class with three possible exceptions the quadratic
  readings are all equal or all distinct. This gives a
  [sufficient test at two auxiliary places](RAY-PAIR.md#4-four-directions-at-three).
- Status on this branch is `[Lean, branch]` 1.424.

**K68. One lift survives corestriction.**
- A compatible local degree-one lift preserves and reflects the
  point condition if all other lifts satisfy it. Applied to K66
  this gives a nonzero rational relaxed class at every admissible
  prime of the source. K63 now needs only the primitive pair.
- Status on this branch is `[Lean, branch]` 1.425–1.426.
  [One fixed term](RAY-TRANSFER.md#1-one-fixed-term).

**K69. A rise anywhere repeats at size two.**
- At exact depth a rise above exponent one implies p² divides
  the quadratic Ш count. It repeats through every maximizing
  singleton outside any finite list. At depth one this converts
  any primitive derivative into a primitive pair.
- Status on this branch is `[Lean, branch]` 1.427.
  [From any rise to a pair](RAY-TRANSFER.md#3-from-any-rise-to-a-pair).

**K70. A missing pair divisor forces equal odd jumps (now excluded by K76).**
- Write Pⱼ for the peak through size j. Failure of the quadratic
  divisor p raised to 2(P₂−1) requires 1 < P₁ < P₂ and
  P₃−P₂ = P₁−1. This needs trace depth at least three.
- Status on this branch is `[Lean, branch]` 1.428.
  [The first possible exception](RAY-TRANSFER.md#the-first-possible-exception).

**K71. One parameter recovers every higher derivative.**
- At a support of size r the deformed norm on the Heegner point
  vanishes below degree r modulo the working modulus. After the
  transversal sum, coefficient r is the derivative point times (−1)ʳ.
  The arithmetic derivative of the conductor acts on the class
  as r times conjugation in the doubled system.
- Status on this branch is `[Lean, branch]` 1.429–1.430.
  [Why one parameter works](DEFORMED-NORM.md#2-why-one-parameter-works).

**K72. A return time reads a global order.**
- At odd p, on a nonempty support, coefficient r+1 returns after
  exactly the order of the class. For a maximizing parent of positive
  exponent with gap g > 0, a full-period child exists precisely when
  the opposite strict group is a product of two cyclic groups of
  order pᵍ.
- Status on this branch is `[Lean, branch]` 1.431.
  [When one child determines the group](DEFORMED-NORM.md#when-one-child-determines-the-group).

**K73. A depth-three obstruction, now excluded by K76.**
- If the pair divisor failed at depth three, no maximizing pair could
  contain a maximizing singleton.
  Every maximizing pair has a fixed strict plane and admits triples
  of full period outside any finite list.
- Status on this branch is `[Lean, branch]` 1.432.
  [The first possible pair shortfall](DEFORMED-NORM.md#5-the-first-possible-pair-shortfall).

**K74. The ray construction can keep both detectors.**
- Both auxiliary primes see the bottom class. When the corresponding
  fixed lifts vanish at the prescribed prime, two corrections remove
  the exceptions while preserving the nonzero reading there.
- Status on this branch is `[Lean, branch]` 1.433.
  [Preserving one reading](PAIR-EXCHANGE.md#3-preserving-one-local-reading).

**K75. A finite descent forces replacement.**
- A collection of such lifts at every remaining detector would
  allow the same cancellation to be repeated. Each step removes
  an element of a finite strict Selmer group. This contradiction
  forces a replacement that preserves or increases the order.
- Status on this branch is `[Lean, branch]` 1.434–1.435.
  [Why the argument repeats](PAIR-EXCHANGE.md#4-removing-readings-in-a-finite-group).

**K76. Every maximizing singleton reaches the pair peak.**
- At every exact trace depth the new prime can avoid any finite set.
  The quadratic layer is divisible by p raised to 2(P₂−1). The
  difference P₂−P₁ gives the order exponent of the largest element
  in the negative strict group at every maximizing singleton.
  It is zero exactly when the negative residual group is a line.
- Status on this branch is `[Lean, branch]` 1.436.
  [The two consequences](PAIR-EXCHANGE.md#1-two-consequences).

**K77. The first even jump bounds every even jump.**
- For j ≥ 1, P₂ⱼ − P₂ⱼ₋₁ ≤ P₂ − P₁. If the first jump from a
  singleton to a pair is zero, all rises occur at odd sizes.
  In the four-family test this leaves the initial equality,
  reaching the ceiling by size 2m−1 at positive depth m, and
  extending all maximizing even supports at the strictly rising
  odd steps. The trace inputs are still required.
- Status on this branch is `[Lean, branch]` 1.436–1.437.
  [The remaining odd steps](PAIR-EXCHANGE.md#6-the-remaining-odd-steps).

**K78. Every maximizing pair reaches the triple peak.**
- At every exact depth the new prime may avoid an arbitrary finite
  set. The positive strict exponent at any maximizing pair is p
  raised to P₃−P₂. The quadratic layer is divisible by p raised
  to 2(P₃−1), independently of an initial plateau.
- Status on this branch is `[Lean, branch]` 1.438–1.440.
  [From a maximizing pair to a maximizing triple](TRIPLE-EXCHANGE.md).

**K79. The first and third gains occur twice each.**
- Write d = P₁−1, e = P₂−P₁ and g = P₃−P₂. The first four positive
  invariant exponents are d, d, g, g. If the third peak reaches
  m+1, the rational primary order is p raised to 2(m−e). A full
  quartic period on one triple suffices.
- Status on this branch is `[Lean, branch]` 1.441–1.442.
  [Two pairs and the rational count](TRIPLE-EXCHANGE.md#5-two-pairs-and-the-rational-count).

**K80. The first remaining extension test is from four sites to five.**
- Given the first plateau and endpoint, compare each later odd
  gain with the next unused positive invariant exponent. Through
  depth two there are no further comparisons.
- Status on this branch is `[Lean, branch]` 1.443.
  [What remains for BSD](TRIPLE-EXCHANGE.md#6-what-remains-for-bsd).

**K81. The average gain after size one is bounded.**
- For j ≥ 1, P₂ⱼ₊₁ ≤ P₁ + j(P₃−P₁). Under the initial plateau
  this is exact while c₂ⱼ = c₂. In particular, repeating the third
  factor at the fifth position forces every maximizing four-site
  support to reach the fifth peak through size six.
- Status on this branch is `[Lean, branch]` 1.444–1.447.
  [The odd tower](FIFTH-PEAK.md).

**K82. A strict decrease has a local test.**
- If P₂ = P₁ but P₅ > P₄+c₄, a triple with a large reading on an
  old site must have all singleton readings between its retained
  sites below the first peak. There are at least two retained sites.
- Status on this branch is `[Lean, branch]` 1.448–1.449.
  [The local test](FIFTH-PEAK.md#5-a-local-test-at-the-first-decrease).

**K83. A common defect controls all definite minima.**
- Assuming the bipartite local data, two fresh readings remove one
  full row of paired factors. A normalized system of visible root
  depth m has a unit somewhere exactly when it has one at size 2m.
  A single arithmetic layer measures the entire rational primary group.
- Status on this branch is `[Lean, conditional]` 1.450–1.453.
  [The first definite unit](DEFINITE-TOWER.md).

**K84. Three values project the Gross simplex.**
- In the four families a hexagonal corner contributes 3. Ordinary
  corners contribute ±1. Except at discriminant −3, divisibility
  of B by three is exactly balance of the two ordinary counts mod 3.
  The twist isomorphism now respects all Selmer conditions.
- Status on this branch is `[Lean]` 1.454–1.456.
  [Arithmetic realizations](ARITHMETIC-LAYERS.md) in 1.457 remain conditional.

## The chain from the configurations to BSD, link by link

| Link | From | To | Status |
|---|---|---|---|
| 1 | the configurations at `p` | equilibrium plus modes, one mode per curve (K7, K8) | `[Lean]` row 0 of the equilibrium; the rest is `[script]`, with the Lean lane running |
| 2 | a mode | the central value: amplitude at a corner, squared, equals `L(E, 1)·L(E^D, 1)/c_D` (K15) | `[Lean]` at the `SmallD` levels and `[Lean]` by T022 at ten levels for inert fundamental D |
| 3 | the central value | Tate's BSD at rank 0: `L(E^D, 1)/Ω = #Ш·∏c_v/#tors²` | `[Lean]` at the strong-BSD instances (1.297, 1.326); in general, the conjecture |
| 4 | `#tors` | the precision of the mode against the equilibrium, and the difference of the two cusps (K10, K11) | `[Lean, branch]` for the six modes (1.355), `[classical]` for the cusps |
| 5 | parity | the mirror at `p` decides whether the central value is forced to vanish; odd modes vanish at the corners (K13) | `[script]`; `[classical]` |
| 6 | rank `> 0` | at split corners, the Heegner point replaces the squared amplitude by a height (Gross–Zagier), with the rank rule of 1.325 | `[Lean]` with Gross–Zagier as a named hypothesis |

## The places: one tiling at each level of infinity

Each place of `ℚ` has its own space, with its own boundary at infinity (CORNERS-PROGRAMME §9). The same
configurations tile each one:

| Place | Space and its infinity | Tiling |
|---|---|---|
| `∞` | `ℍ`, with the cusps `ℚ ∪ {∞}` | `X₀(p)`, by triangles |
| `ℓ ≠ p` | the tree, with ends `P¹(ℚ_ℓ)` | the Ramanujan isogeny graph |
| `p` | the division algebra | the mirror |
| `∞` on `B` | compact | the Voronoi cells and their finite symmetries |

In the tower of levels `(2, 3, N)`:
- `N = 3, 4, 5` tile the sphere (finite);
- `N = 6` tiles the flat plane by the hexagonal lattice `ℤ[ρ]`, a corner;
- `N ≥ 7` tile the hyperbolic plane;
- `N = ∞` puts a vertex at infinity.

## Open, in order of value for BSD

1. **Construct the class list at arbitrary odd prime level.** Finite tables at 13 levels (1.334).
   `[Lean]` T022 proves the trace formula for
   every positive m on any supplied class list (1.353).
2. **Strong BSD for a corner twist,** with `#Ш` read off `ψ_E(corner)²`. At conductor 99 the quotient
   `L/Ω = m₁₁(−3)²/4` and `Ш[2] = 0` are proved (1.338). What remains is `Ш[p] = 0` at odd `p`, through a level-99
   Heegner system. `lane/amplitude-sha` covers the family.
3. **The mirror in Lean.** At each level: the isometry pairing, `B(p)` = the mirror permutation, and the parity of each
   `ψ_E`. In general: the Frobenius involution on the Brandt module. Task T021.
4. **The Ramanujan property in Lean** at the 13 levels, as a finite Sturm certificate. Task T021.
5. **Uniform corner counts** for every class list (`#{w = 2} = [p ≡ 3 (4)]`, `#{w = 3} = [p ≡ 2 (3)]`). This needs
   Eichler's embedding numbers over a general `ClassList` (lane `deep/corners-integers`, open item 1).
6. **The cuspidal group in Lean.** The order of `(0) − (∞)` at the levels where `J₀(p)` is an elliptic curve (11, 17,
   19), matched with the torsion already in the corpus.
