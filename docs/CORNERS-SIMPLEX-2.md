# Corners: the simplex at levels with irrational Hecke fields, in Lean

This report covers the second round of `tau-track/TauTrack/Corners/Simplex/`: the modules
`Orbit.lean`, `Orbits{43,53,67,73,89,109,113}.lean` and `Mirror{43,53}.lean`. It also covers the
scripts `scripts/numerics/convex_hulls/hecke_orbits.py`, `gen_orbit_levels.py` and
`orbit_twists.py`. The first round is `docs/CORNERS-SIMPLEX.md` (STRUCTURES 1.339), whose
notation is used unchanged:

- `e(D)` is the embedding vector;
- `eisLine` is the equilibrium line, the constant vectors;
- `degZero` is the space of degree-zero vectors;
- `hyperplane ψ` is `ψ^⊥`;
- `GrossProp64` is Gross's Proposition 6.4 for `c_D`, as a named hypothesis.

The aim was the statement "Gross's point at the equilibrium ⟺ every twist vanishes" at the prime
levels where some newforms have irrational Hecke fields.

## 0. The orbits, checked with PARI

PARI's `mfinit([p, 2, 1], 0)`, `mfeigenbasis` and `mffields` give the following Galois orbits of
newforms of weight 2 on `Γ₀(p)`. `w_p` is the Atkin–Lehner sign and `ε = −w_p` is the root
number.

| `p` | `h` | orbit dimensions | irrational Hecke polynomials (`w_p`) | line primes |
|---|---|---|---|---|
| 43 | 4 | `[1, 2]` | `y² − 2` (−1) | 2, 3, 5, 7 |
| 53 | 5 | `[1, 3]` | `y³ − y² − 3y + 1` (−1) | 2, 3, 5, 7 |
| 67 | 6 | `[1, 2, 2]` | `y² − y − 1` (−1); `y² − y − 1` (+1) | 2, 3, 5, 7 / 2, 3, 7, 11 |
| 73 | 6 | `[1, 2, 2]` | `y² − y − 3` (−1); `y² − y − 1` (+1) | 2, 3, 5, 11 / 2, 3, 5, 11 |
| 89 | 8 | `[1, 1, 5]` | `y⁵ − 2y⁴ − 6y³ + 4y² + 4y − 2` (−1) | 2, 3, 5, 7, 11 |
| 109 | 9 | `[1, 3, 4]` | `y³ − y² − 2y + 1` (+1); `y⁴ − y³ − 5y² + 4y + 3` (−1) | all `ℓ ≤ 11` |
| 113 | 10 | `[1, 2, 3, 3]` | `y² − 3` (−1); `y³ − y² − 4y + 1` (−1); `y³ − y² − 2y + 1` (+1) | 3, 5, 11 / 2, 3, 7, 11 / all |

**Corrections to the task statement.**

- 67 has orbit dimensions `[1, 2, 2]`, not `[1, 2]` (`dim S₂(Γ₀(67)) = 5`). Both 2-dimensional
  orbits have Hecke field `ℚ(√5)`: the first has `w_67 = −1` and the second has `w_67 = +1`.
- 73 also has `[1, 2, 2]`, with Hecke fields `ℚ(√13)` (`w_73 = −1`) and `ℚ(√5)` (`w_73 = +1`).
- 113 has `[1, 2, 3, 3]`, not `[1, 2, 3]`.

**Line primes.** A *line prime* of an orbit is a prime `ℓ ≤ 11` at which the `a_ℓ(y)`-eigenspace
of `B(ℓ)` over `K = ℚ[y]/(P)` is a line. This was computed exactly with PARI `matker` over `K`.
The prime 3 is a line prime of every orbit. `hecke_orbits.py` asserts that each orbit has one.

**The rational newforms.** The rational newforms with `w_p = +1` are at 43 (43a1), 53 (53a1) and
89 (`psi89_1`). Their `ψ` is odd under the mirror.

## 1. The generic layer (`Orbit.lean`)

Fix an orbit with Hecke polynomial `P` of degree `d` and integer vectors `v_0, …, v_{d−1}` of
degree zero. At a real root `α` of `P` the Brandt eigenvector is
`ψ(α) = Σ_k α^k v_k` (`psiAt`).

All the Hecke fields here are totally real. The `d` real roots are the `d` embeddings of `K`, so
"every Galois conjugate" is "every root `m : Fin d`".

**Pairings and Vandermonde.**

- `psiAt_dotProduct`: `⟨ψ(α), e⟩ = Σ_k α^k ⟨v_k, e⟩`. The vector of amplitudes is `ampVec`.
- `forall_psiAt_dotProduct_eq_zero_iff`: `⟨ψ(α_m), e⟩ = 0` at every root iff every amplitude
  `⟨v_k, e⟩` vanishes. The proof uses Mathlib's
  `Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero` (the Vandermonde determinant).
- `sum_sq_psiAt_dotProduct_eq_zero_iff`: the same condition is the vanishing of the trace form
  `Σ_m ⟨ψ(α_m), e⟩²`.
- `psiAt_dotProduct_eq_zero_iff_of_irrational`: for `d = 2`, one irrational root suffices.
- The `natCast` versions of these are for `e : ι → ℕ`.

**Roots.**

- For quadratics: `quadRoots`, `quadRoots_eq_int`, `quadRoots_injective` and
  `irrational_quadRoots`.
- For `d ≥ 3`:
  - `isolatedRoot` takes a sign change on a rational interval and uses Mathlib's
    `intermediate_value_Ioo`.
  - `injective_of_isolating` shows that disjoint isolating intervals give distinct roots.

**Eigen-equations.** `rows_of_coords` turns integer identities into `B(ℓ) φ = a_ℓ(α) φ` with
`φ_j = w_j ψ(α)_j`, at every root. The integer identities are
`Σ_j R_ij v_t,j = 2 w_i Σ_k M_tk v_k,i`, where `M` is the matrix of multiplication by `a_ℓ(y)`
modulo `P`, and they are checked by `decide`. `bQ_mulVec_eq_of_rows` and `bQ_one_of_rows` connect
this to the corpus's `thetaData{p}.bQ`.

**Spanning.**

- `degZero_le_span_of_cert`: an integer certificate `X`, `den` with
  `Σ_k X_ik ψ_k = den (δ_i − δ_{i₀})` shows that a family spans `degZero`.
- `eq_top_of_degZero_le` adds the constant vector to give the whole space.
- `mem_span_psiAt`: each `v_k` lies in the span of the `ψ(α_m)`, by Vandermonde again.

**The mirror.**

- `sum_mul_eq_zero_of_odd`: if `σ` is an involution, `u ∘ σ = −u` and `e ∘ σ = e`, then
  `⟨u, e⟩ = 0`.
- `psiAt_natCast_eq_zero_of_odd` is the same statement for an orbit with every `v_k` odd.

**The theta series.**

- `orbitForm`: the normalised theta series `φ_{a₀}⁻¹ Σ_k α^k · rowForm(v_k)`, a cusp form on
  `Γ₀(N)`.
- `coeff_orbitForm`: its coefficients are `(B(m) φ)_{a₀} / φ_{a₀}`.
- `coeff_one_orbitForm` and `orbitForm_ne_zero`: coefficient 1 is 1, and the form is nonzero.
- `coeff_orbitForm_of_eigen`: at an eigen-equation, coefficient `ℓ` is `a_ℓ(α)`.

**Gross's formula with real coefficients.**

- `GrossFormulaReal g hD_fund w ψ e` is a named hypothesis, in the corpus's uniform shape
  `√|D| L(g, 1) L(g ⊗ χ_D, 1) = 2π² ⟨g, g⟩ ⟨ψ, e⟩² / Σ_i w_i ψ_i²`. See §6.
- `mul_eq_zero_iff_of_grossFormulaReal`: given the hypothesis, `L(g, 1) L(g ⊗ χ_D, 1) = 0` iff
  `⟨ψ, e⟩ = 0`.

## 2. The levels (`Orbits{p}.lean`, generated by `gen_orbit_levels.py`)

**Per orbit `o`.** For each orbit with Hecke polynomial `P`, the module gives:

- `orbV{p}_o`, the vectors `v_k`, with `orbV{p}_o_deg` showing they have degree zero;
- `orbRoots{p}_o`, the `d` real roots, with `_eq` (`P(α) = 0`) and `_injective`;
- for every `ℓ ∈ {2, 3, 5, 7, 11}`, `orbEigen{p}_o_ℓ`: `B(ℓ) φ = a_ℓ(α) φ` at every root;
- `orbForm{p}_o m`, the theta series at the `m`-th root;
- `coeff_one_orbForm…` and `coeff_ℓ_orbForm…`: coefficient 1 is 1 and coefficient `ℓ` is `a_ℓ(α)`;
- `orbTrace{p}_o`: the trace-form criterion;
- `orbOne{p}_o` (`d = 2`): one root suffices;
- `orbOdd{p}_o` for the orbits with `w_p = +1`: these are odd under the mirror.

**Equilibrium line and spanning (Target 1).**

- `mem_eisLine_iff_amps_{p}`: `e` is at the equilibrium iff `⟨ψ_f, e⟩ = 0` for the rational
  newforms and every amplitude `⟨v_k, e⟩` vanishes. The certificate is `orbCert{p}`.
- `mem_eisLine_iff_orbits_{p}`: iff `⟨ψ_g, e⟩ = 0` for every newform `g` of level `p`, Galois
  conjugates included.
- `eisLine_eq_iInf_{p}`: over `ℝ`, the equilibrium line is the intersection of the `h − 1`
  hyperplanes `ψ_g^⊥`.
- `span_eigBasis{p}`: the Eisenstein vector `(1/w_i)` and the `h − 1` cusp eigenvectors span
  `ℝ^h`.
- `mem_eisLine_iff_of_mirror_{p}`: for a mirror-invariant `e`, only the orbits with `w_p = −1`
  matter.

**The L-function side (Target 2).**

- `mem_eisLine_iff_L_{p}` (43, 53, 67, 73, 109, 113: the levels with a single rational newform)
  assumes `GrossProp64` and `GrossFormulaReal` for every orbit newform. Under these, `e(D)` is at
  the equilibrium iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` of level `p`.
- `mem_eisLine_iff_L_of_mirror_{p}` (all seven levels, 89 included) covers `e(D)` with
  `e(D) ∘ σ = e(D)`. There, `e(D)` is at the equilibrium iff the central products of the newforms
  with `w_p = −1` vanish. At 89 the second rational newform `psi89_1` has `w_89 = +1` and is
  mirror-odd, so it drops out. The corpus has no cusp form or Gross formula for `psi89_1`.

## 3. Instances (Target 3)

**Per-`D` hyperplanes.** For every `D` with an embedding vector, `orbHyper{p}_{D}` records which
hyperplanes contain `e(D)`:

- for the rational newforms, the decided value of `⟨ψ_f, e(D)⟩`;
- for an orbit, either `orbOn{p}_o_{D}` (every amplitude is 0, at every root) or
  `orbOff{p}_o_{D}` (no root is on the hyperplane).

`orbOff` is proved by a Bezout identity `U·A + V·P = r ≠ 0` between the amplitude polynomial `A`
and `P`, checked by `linear_combination`.

**At the equilibrium.** No listed `D` at any level has `e(D)` constant. So no Gross point of the
lists is at the equilibrium.

**On the hyperplanes of exactly one root-number-+1 newform or orbit.** The hyperplanes of the
`w_p = +1` forms contain every mirror-invariant `e(D)`, so they are not counted.

| `p` | `D` | `e(D)` on | off |
|---|---|---|---|
| 67 | −83, −131 | rational `psi67_0` | orbit `y² − y − 1` (both roots) |
| 73 | −31, −59 | orbit `y² − y − 3` (both roots) | rational `psi73_0` |
| 109 | −59, −67 | rational `psi109_0` | orbit `y⁴ − y³ − 5y² + 4y + 3` |
| 113 | −71 | orbit `y³ − y² − 4y + 1` (all three roots) | rational, orbit `y² − 3` |

At 43 and 53 every listed `D` is off the orbit hyperplanes, at every root. At 89 every listed
`D` is off `psi89_0` and off the quintic orbit.

**L-side instances.** These use `GrossFormulaReal` as a named hypothesis at the `D` named:

- `L_one_ne_zero_orb{p}_o`: `L(g, 1) ≠ 0` at every root, from a `D` that is off the hyperplane.
  It is proved for 43 (`D = −4`), 53 (`D = −3`), 67 (`D = −4`), 73 (`D = −7`), 89 (`D = −3`),
  109 (quartic) and 113 (`y² − 3`, and the cubic with `w = −1`).
- `twist_eq_zero_orb73_1_m31` and `twist_eq_zero_orb73_1_m59`: `L(g ⊗ χ_D, 1) = 0` for both
  newforms of the orbit `y² − y − 3`, at `D = −31` and `D = −59`.
- `twist_eq_zero_orb113_2_m71`: `L(g ⊗ χ_{−71}, 1) = 0` for all three newforms of the cubic orbit
  `y³ − y² − 4y + 1`.

**PARI cross-check (`orbit_twists.py`).** For each level, listed `D` and newform `g` (every
conjugate), the script computes `L(g, 1)` and `L(g ⊗ χ_D, 1)` with `lfunmf` and `lfuntwist`. It
compares the vanishing of the product (threshold `10⁻¹²`) with the exact amplitudes. The values
are printed, never asserted.

| `p` | listed `D` | orbit rows | matches |
|---|---|---|---|
| 43 | 13 | 26 | 26 |
| 53 | 12 | 24 | 24 |
| 67 | 11 | 33 | 33 |
| 73 | 10 | 30 | 30 |
| 89 | 10 | 30 | 30 |
| 109 | 10 | 30 | 30 |
| 113 | 11 | 44 | 44 |

All 217 orbit rows match: an orbit's product of central values vanishes at every conjugate
exactly where its exact amplitudes all vanish, and nowhere else. The matches recorded:

- At 67, `L(67a1 ⊗ χ_D, 1) = 0` exactly at `D = −83, −131`, where `psi67_0` is on, while the
  twists of the `ℚ(√5)` orbit with `w = −1` are nonzero there.
- At 73, conversely, the twists of the rational curve are nonzero at all ten `D`. The twists of
  both conjugates of the `ℚ(√13)` orbit vanish at `D = −31, −59`.
- At 113, `D = −71`, all three conjugates of the cubic orbit with `w = −1` have vanishing twist,
  and the rational curve and the `ℚ(√3)` orbit do not.
- The orbits with `w_p = +1` have `L(g, 1) = 0` (numerically below `10⁻¹²`) at every conjugate.
  Their twisted values at the listed `D` also vanish, matching `orbOdd`.

**Orders of vanishing (`orbit_twists.py --orders`).** These use PARI's `lfunorderzero` and are
numerical, so they are printed, not asserted.

- **Order 2 at every vanishing twist of a `w_p = −1` newform at a listed `D`.**
  - 67a1 at `D = −83, −131`.
  - Both conjugates of `y² − y − 3` at 73, `D = −31, −59`.
  - The rational newform at 109, `D = −59, −67`.
  - All three conjugates of `y³ − y² − 4y + 1` at 113, `D = −71`.

  So the twists of the rational curves at 67 and 109 have analytic rank 2. At 73 and 113 the
  vanishing is carried by the whole irrational orbit.
  - Shimura's Galois equivariance of `L(g ⊗ χ_D, 1)/Ω` makes the vanishing Galois-invariant.
  - The root number `+1` makes each order even.
  - That every conjugate has order exactly 2 is observed numerically.
- **Order 1 for every newform with `w_p = +1`**: 43a1, 53a1, `psi89_1`, and every conjugate of the
  orbits `y² − y − 1` at 67 and 73 and `y³ − y² − 2y + 1` at 109 and 113.

## 4. The mirror at 43 and 53 (Target 4; `Mirror43.lean`, `Mirror53.lean`)

The `Corners/Twists` modules at 43 and 53 were built in this worktree, one at a time:
`Q43Theta2_0`, `Q43Hecke`, `Q43Gross`, `Q43GrossSmall`, `Rule`, `Vanishing43`; `Q53Theta2_0`,
`Q53Theta2_1`, `Q53Hecke`, `Q53Gross`, `Q53GrossSmall`, `Vanishing53`. The new modules contain the
following.

**Newform and mirror.**

- `mul_eq_zero_iff_mem_hyperplane_{p}`: from `Corners.Twists.gross_formula_{p}` and
  `GrossProp64`, `L(f, 1) L(f ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ^⊥`.
- `mirror{p}`: the mirror permutation, as data. It is `(0, 1, 3, 2)` at 43 and
  `(0, 2, 1, 3, 4)` at 53. It was computed in `gross_points.py` from the isomorphisms of the
  norm forms of the maximal orders.
- `mirror{p}_involutive` and `w{p}_comp_mirror`: `σ` is an involution that preserves the weights.
- `psi{p}_0_odd`: `ψ ∘ σ = −ψ`.

**Vanishing at invariant points.**

- `mem_hyperplane_of_mirror_{p}`: every `σ`-invariant `e` lies on `ψ^⊥`.
- `mul_eq_zero_of_mirror_{p}`: with `GrossProp64`, `L(f, 1) L(f ⊗ χ_D, 1) = 0` at every
  `σ`-invariant Gross point. This is consistent with root number `−1`.

**New discriminants.**

- The new `D` are `D = −q` with `q ≡ 3 mod 4` prime, `q ≤ 151` and `χ_D(p) = −1`: 12 at 43 and 11
  at 53.
- For each new `D` the module proves:
  - `fund_{D}`, by `isPrimeDiscriminant_neg_prime`;
  - the embedding numbers `emb{p}_{D}_i`, by `ncard_ternSet_eq` / `tf_box`, with one
    `decide +kernel` per class over a box of side at most `2·7 + 1`;
  - `emb{p}_{D}`.
- `emb{p}_comp_mirror_{D}`: `e(D) ∘ σ = e(D)` for every listed `D`, including the corpus's
  `D = −4` (43) and `D = −3` (53).

**Orbit modules.** `Orbits43` and `Orbits53` give the orbits `y² − 2` and `y³ − y² − 3y + 1`
(both `w = −1`), and every listed `D` is off their hyperplanes at every root (`orbOff`).

- With `GrossFormulaReal` at a given `D`, `mul_eq_zero_iff_of_grossFormulaReal` then gives
  `L(g, 1) L(g ⊗ χ_D, 1) ≠ 0`.
- The instance stated is `L_one_ne_zero_orb{43,53}_1`.
- PARI agrees: `L(g, 1) ≈ 0.62, 0.92` at 43 and `1.07, 0.90, 0.53` at 53, and no twist vanishes.

## 5. Stretch: 89, 109, 113

All three are done at the same level as 67 and 73:

- the eigen-equations for `ℓ ≤ 11` at every root (quintic at 89; cubic and quartic at 109; two
  cubics and a quadratic at 113), with roots isolated by rational intervals;
- the spanning certificates;
- the per-`D` hyperplanes;
- the L-side.

At 89 the full `mem_eisLine_iff_L_89` (without the mirror) is not stated; see §7.

## 6. Named hypotheses

1. **`GrossProp64 p latAll{p} hD_fund (grossPoint w{p} (emb{p} D))`** is the corpus's statement
   of Gross 1987, Prop. 6.4, for `c_D`. It is used unchanged.
2. **`GrossFormulaReal (orbForm{p}_o m) hD_fund w{p} (psiAt orbV{p}_o (orbRoots{p}_o m)) (emb{p} D)`**
   is Gross's formula for the newform at the `m`-th root of orbit `o`. Its source is Gross 1987,
   Prop. 11.2 and Cor. 11.6, which hold for every newform of prime level and every negative
   fundamental `D` with `χ_D(p) = −1`.
   - It is stated for the theta series `orbForm{p}_o m`. That is the newform by classical facts
     that are not formalised here; the doc comment of `GrossFormulaReal` records them.
     - `ψ(α)` spans the `a_3(α)`-eigenline of `B(3)`. This was checked exactly in PARI, not in Lean.
     - The Brandt matrices commute, so `ψ(α)` is an eigenvector of every `B(m)`.
     - Its normalised theta series is therefore the newform (Eichler 1955; Gross 1987, Prop. 4.4
       and §5).
   - The constant `2π²` and the normaliser `Σ w_i ψ_i²` were checked against
     `GrossPrime/Formula.lean`: `gross_formula_of_orth` has `8π² ⟨f, f⟩ wpair(ψ, c)² / wpair(ψ, ψ)`,
     with `wpair(ψ, grossPoint) = ⟨ψ, e⟩ / 2`.
   - The hypothesis does not contain the conclusion. It is an identity of L-values with the
     amplitude, and the theorems derive the vanishing or non-vanishing from the exactly computed
     amplitude.

No other hypothesis is assumed. There is no `sorry`, `axiom` or `native_decide`.

## 7. Open items, with the reason each stopped

- **`orbForm` is identified with the newform only through coefficients 1 and `ℓ ≤ 11`.**
  - What is missing in Lean: commutativity of the Brandt matrices, the line property of `B(3)`,
    and the newforms over `K` as objects with their own `q`-expansions.
  - A Sturm-bound identification would need coefficients up to `(p + 1)/6` (13 at 73, 19 at 113).
    The corpus's representation numbers `rep_latAll{p}` stop at `m ≤ 11`.
- **The line property itself** is an exact PARI kernel computation over `K`, not a Lean theorem.
  An `(h − 1)`-minor of `B(3) − a_3(α)` with a Bezout certificate would prove it. It was not done
  this round.
- **Eigenvectors over `K` as `AdjoinRoot` or `NumberField` elements** were not built. The
  eigenvectors are realised at the `d` real roots, that is, at the real embeddings of the totally
  real field `K`. The L-functions and the Petersson product in the corpus live over `ℝ` and `ℂ`,
  so the embeddings are where the L-side is stated. The Galois action appears as the permutation
  of the roots.
- **Gross's formula for irrational newforms** is a named hypothesis (§6). Generalising the corpus's
  `gross_formula` (rational newform, integer `ψ`) to `K` was not attempted.
- **`mem_eisLine_iff_L_89` without the mirror** needs a cusp form and Gross's formula for the
  second rational newform `psi89_1`. The corpus has `IsWeightTwoHeckeSeq` only for `psi89_0`.
  The mirror version `mem_eisLine_iff_L_of_mirror_89` covers every listed `D`, since each is
  `σ`-invariant (`emb89_comp_mirror_*`, round two).
- **The general mirror** (`e(D) ∘ σ = e(D)` for all `D`) is proved only per listed `D`. It remains
  task T021.

## 8. Build, memory and axioms

- Each new module was built separately with
  `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 … lake build TauTrack.Corners.Simplex.<M>`.
  Every build exits 0, and no warning comes from a `Corners/Simplex` file.
- The peak maximum resident set size reported by `/usr/bin/time` is 6.19 GB (`Orbits113`), which
  includes the memory-mapped imports. No build was killed.
- Python ran under a 4 GB cap.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for:
  - the generic lemmas `forall_psiAt_dotProduct_eq_zero_iff`, `sum_sq_psiAt_dotProduct_eq_zero_iff`,
    `mul_eq_zero_iff_of_grossFormulaReal` and `coeff_orbitForm_of_eigen`;
  - `mem_eisLine_iff_L_{43,53,67,73,109,113}`, `mem_eisLine_iff_orbits_89`,
    `eisLine_eq_iInf_67` and `span_eigBasis{43,53,67,89,109,113}`;
  - `mem_eisLine_iff_of_mirror_43`, `mul_eq_zero_of_mirror_43`, `emb43_comp_mirror_m139` and
    `emb53_comp_mirror_m151`;
  - `orbEigen67_1_2`, `coeff_11_orbForm67_1`, `orbHyper67_m83`, `orbHyper53_m31` and
    `orbHyper89_m127`;
  - `orbTrace73_1`, `orbOne73_1`, `twist_eq_zero_orb73_1_m31`, `twist_eq_zero_orb73_1_m59` and
    `twist_eq_zero_orb113_2_m71`.
- `mem_eisLine_iff_L_of_mirror_{p}` and `L_one_ne_zero_orb89_2` were added after that check and
  were checked again with the same result (§9).
- `octo` searches (Mathlib, Lean toolchain v4.37.0-rc1):
  - "Vandermonde determinant nonzero iff nodes injective" found
    `Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero`, which is now used.
  - "between consecutive squares is not a square" found `norm_num`'s `IsSquare` extension, which
    is now used.
  - "intermediate value root in open interval" found `intermediate_value_Ioo'`, which is used.
  - "eigenvector … number field Galois conjugate" found only `Module.End.HasEigenvector`, with no
    Brandt or Hecke-field API.
  - "odd function sum over involution" found `Function.Odd.sum_eq_zero` and
    `Finset.sum_involution`. The local `sum_mul_eq_zero_of_odd`, a three-line proof by
    reindexing, was kept.

## 9. Final axiom check

The check imports the seven `Orbits{p}` modules (and through them `Orbit`, `Mirror43` and
`Mirror53`). It covers 44 declarations: those listed in §8, plus:

- `mem_eisLine_iff_L_of_mirror_{43,53,67,73,89,109,113}`;
- `L_one_ne_zero_orb89_2`, `mul_eq_zero_iff_mem_hyperplane_43` and `mul_eq_zero_of_mirror_53`;
- `eisLine_eq_iInf_73` and `orbEigen113_2_11`.

Each depends on exactly `[propext, Classical.choice, Quot.sound]`. Peak RSS of the check was
5.75 GB.

**Classical links (recalled).**

- M. Eichler (1955), for Brandt matrices and theta series.
- B. Gross, *Heights and the special values of L-series* (1987), Prop. 4.4, Prop. 6.4, Prop. 11.2
  and Cor. 11.6.
- G. Shimura (1977), for the Galois equivariance of central values.
- J.-L. Waldspurger (1981).

No novelty is claimed.
