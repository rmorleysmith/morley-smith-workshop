# Corners: the Gross point in the simplex, in Lean

This report covers the Lean files under `tau-track/TauTrack/Corners/Simplex/` and the generators
`scripts/numerics/convex_hulls/gen_simplex_levels.py` and `gen_unit_polygons.py`. They put the
geometry of the convex-hulls probe (`docs/CONVEX-HULLS.md`, STRUCTURES 1.336) into Lean. The
theorems are steps toward the workshop conjecture of STRUCTURES 1.251, that the lattice identities
are Tate's BSD.

## 0. Setting and normalisations

Fix a prime `p` and the definite quaternion algebra ramified at `p` and `∞`. Let it have `h`
classes of maximal orders `O_i`, with `#O_i^× = 2 w_i`. The corpus's notation and normalisations
are used unchanged. Each was checked against the source files.

**The Gross point.**

- `e(D)_i = emb{p} D i` is the number of optimal embeddings of `O_D` into `O_i`, counted as
  `ternSet (S{p} i) (−D)` (`GrossPrime/Q{p}Gross.lean`).
- `grossPoint w e = (e_i / 2w_i)_i`.
- `wpair w u v = Σ_i w_i u_i v_i`.

**Module coefficients.**

- `ψ = psi{p}_0` are module coefficients of degree zero, `Σ_i ψ_i = 0`.
- The function on classes is `f_i = w_i ψ_i`.
- At 11, `ψ = (1, −1)`, `w = (2, 3)` and `f = (2, −3)`.

**The amplitude.**

- The amplitude is `⟨ψ, e(D)⟩ = Σ_i ψ_i e_i(D)`.
- It equals `2·wpair w ψ (grossPoint w e)`.

**The corpus's Gross formula.** In the uniform shape (`GrossPrime.Formula`, `Agree.lean`) it reads

  `√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 2π² ⟨f, f⟩ · ⟨ψ, e(D)⟩² / q`,  `q = Σ_i w_i ψ_i²`.

The values of `q` are:

| Level | 11 | 17 | 19 | 67 | 73 | 89 | 109 | 113 |
|---|---|---|---|---|---|---|---|---|
| `q` | 5 | 4 | 3 | 5 | 6 | 10 | 4 | 12 |

**The equilibrium.**

- In the coordinates `e` the equilibrium line is the constant vectors. This is
  `Corners.Trace.eisLine`, the Eisenstein line.
- In the simplex, `μ(e)_i = (e_i / w_i) / Σ_j e_j / w_j` (`simplexPoint w e`).
- The equilibrium point is `μ₀ = μ(1)` (`equilibrium w`), with `μ₀_i ∝ 1/w_i`. This is Eichler's
  mass distribution.

## 1. The amplitude is the displacement from the equilibrium (`Basic.lean`, `GrossLine.lean`)

`Basic.lean` works over any field `K` and any finite index type. It proves the following.

**The amplitude cannot see the equilibrium.**

- `dotProduct_add_of_mem_eisLine`: for `ψ` of degree zero (`degZero`), `⟨ψ, e + v⟩ = ⟨ψ, e⟩` for
  every `v` on the equilibrium line.
- `dotProduct_add_smul_one`: the same, for `v = a·1`.

**The amplitude is the displacement.**

- `dotProduct_eq_mass_mul_displacement`: `⟨ψ, e⟩ = M(e) · Σ_i w_i ψ_i (μ(e)_i − μ₀_i)`, where
  `M(e) = Σ_i e_i / w_i` is the mass.

**Two classes.**

- `dotProduct_eq_zero_iff_of_fin_two`: for `h = 2` and `ψ ≠ 0` of degree zero, `⟨ψ, e⟩ = 0` holds
  if and only if `e` is on the equilibrium line.
- `eisLine_eq_hyperplane_of_fin_two`: the same, as an equality of subspaces.

**Any number of classes.**

- `eisLine_le_hyperplane`: each degree-zero hyperplane `ψ^⊥` contains the equilibrium line.
- `eisLine_eq_iInf_degZero`: the equilibrium line is the intersection of all of them.
- `eisLine_eq_iInf_hyperplane`: it is also the intersection over any family spanning `degZero`.
- `mem_eisLine_iff_forall_cuspSpace`: the same, in Gross's normalisation: the `w`-pairing with the
  cuspidal subspace `Corners.Trace.cuspSpace`.

**The simplex.**

- `simplexPoint_mem_simplex`: `μ(e)` lies in the standard simplex when `e ≥ 0` and `e ≠ 0`.
- `simplexPoint_eq_equilibrium_iff`: `μ(e) = μ₀` if and only if `e` is on the equilibrium line.
- `simplexPoint_eq_single`: `μ(e)` is the vertex at `c` if and only if `e` is supported on `c`.

`GrossLine.lean` specialises these facts to the corpus's data.

- `mul_eq_zero_iff_of_gross_formula`: from any identity of the shape above with `f ≠ 0` and
  `q ≠ 0`, `L(f, 1)·L(f ⊗ χ_D, 1) = 0` if and only if `⟨ψ, e⟩ = 0`.
- `twist_eq_zero_iff_mem_eisLine_of_fin_two`: the same with `h = 2` and `L(f, 1) ≠ 0`.
- `grossPoint_eq_half_smul`, `simplexPoint_eq_grossPoint_div`, `wpair_eis`, `wpair_add_eis`: the
  corpus's `grossPoint` and `wpair` in this language.
- `fixed_of_comp_eq_of_single`: a pure vertex is fixed by every symmetry of `e`.

## 2. Central vanishing is equilibrium at 11, 17 and 19 (`Level11/17/19.lean`)

The generated files `Level{p}.lean` are in namespace `Corners.Simplex.Q{p}`. For `p = 11, 17, 19`
(`h = 2`) they prove the following.

**For every `D`.** Let `D` be a negative fundamental discriminant with `χ_D(p) = −1`, and assume
Gross's Proposition 6.4 for `c_D` (`hP : GrossProp64 …`).

- `twist_eq_zero_iff_equilibrium_{p}`: **`L(f ⊗ χ_D, 1) = 0 ⟺ e(D)` lies on the equilibrium
  line.**
- `twist_eq_zero_iff_emb_eq_{p}`: equivalently, `e_0(D) = e_1(D)`.
- `twist_eq_zero_iff_simplexPoint_{p}`: equivalently, `μ(e(D)) = μ₀`. This one also assumes
  `e(D) ≠ 0`.

**For every inert `D` at once.**

- `twist_eq_zero_iff_equilibrium_{p}_of_forall` has the same conclusion under a single hypothesis
  `hAll`: Proposition 6.4 for every inert `D`.
- `hAll` is the statement of step 4 of task T022: Proposition 6.4 for every fundamental `D` with
  `p` inert, at `Θ.L = latAll{p}` (the field `L` of `thetaData{p}` is `latAll{p}` by definition).
  T022 derives `gross_formula_{p}_all` from it. When T022 lands, its discharge lemma is passed as
  `hAll`, up to the order of its arguments; alternatively, `gross_formula_{p}_all` can be passed to
  `twist_eq_zero_iff_mem_eisLine_of_fin_two` directly.

**For each `D` in the corpus's lists, unconditionally.**

- `twist_eq_zero_iff_equilibrium_{p}_{D}`: these use the corpus's per-`D` formulas
  `gross_formula_{p}_m{|D|}`, `_neg_three` and `_neg_four`.

**At the equilibrium points.** For each listed `D` at the equilibrium:

- `equilibrium_{p}_{D}`: `e(D)` lies on the equilibrium line.
- `twist_eq_zero_{p}_{D}`: `L(f ⊗ χ_D, 1) = 0`.
- `simplexPoint_eq_equilibrium_{p}_{D}`: `μ(e(D)) = μ₀`.

The equilibrium points are:

- level 11: `D = −47`, `−103`;
- level 19: `D = −23`, `−83`;
- level 17: none among the corpus's nine `D`.

**`L(f, 1) ≠ 0`** is taken from the corpus:

- 11: `central_values_ne_zero_11_neg_four`;
- 17: `central_values_ne_zero_17_neg_three`;
- 19: `central_values_ne_zero_19_neg_four`.

## 3. Hyperplanes at `h ≥ 3` (`Level67/73/89/109/113.lean`, `Level89Odd.lean`, `Level37.lean`)

**For each newform the corpus has.** At `p = 67, 73, 89, 109, 113`, for the rational newform of
`psi{p}_0`:

- `mul_eq_zero_iff_mem_hyperplane_{p}` (given `hP`): **`L(f, 1)·L(f ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ_f^⊥`**.
- `twist_eq_zero_iff_mem_hyperplane_{p}`: `L(f ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ_f^⊥`, using `L(f, 1) ≠ 0`.
  The sources are `central_values_ne_zero_67_neg_four`, `_73_m7`, `_89_neg_three`, `_109_m11` and
  `_113_neg_three`.
- `twist_eq_zero_of_equilibrium_{p}`: the equilibrium line lies in every hyperplane, so
  equilibrium forces vanishing.
- `mul_eq_zero_iff_mem_hyperplane_{p}_{D}`: the per-`D` instances, unconditional.

**Off the equilibrium.** At `h ≥ 3` the hyperplane is strictly larger than the line. The corpus's
lists contain Gross points that lie on `ψ_f^⊥` but off the equilibrium line:

- 67: `D = −83`, `−131`;
- 109: `D = −59`, `−67`.

For these the files prove three facts: `mem_hyperplane_{p}_{D}`, `not_mem_eisLine_{p}_{D}`, and
`twist_eq_zero_{p}_{D}`, the last being `L(f ⊗ χ_D, 1) = 0`.

**Level 89, the second rational newform** (`Level89Odd.lean`). The second rational newform is
`g = form89_1` (`TernarySplit/Q89Eigen.lean`), with Brandt vector `psi89_1`.

- `gross_formula_89_odd`: Gross's formula for `g`. It uses the same inputs as the corpus's
  `gross_formula_89` together with the named hypothesis `hhecke` (§5).
- `mul_eq_zero_iff_mem_hyperplane_89_odd`: `L(g, 1)·L(g ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ psi89_1^⊥`.
- `mul_eq_zero_iff_mem_two_hyperplanes_89`: both products vanish exactly on the intersection of the
  two hyperplanes.
- `eisLine_le_two_hyperplanes_89`: that intersection contains the equilibrium line.
- `psi89_1_comp_mirror`: `psi89_1` is odd under the mirror.
- `mem_hyperplane_odd_of_comp_mirror`: so its hyperplane contains every mirror-invariant vector.
- `mul_eq_zero_89_odd_{D}`: for every listed `D`, `L(g, 1)·L(g ⊗ χ_D, 1) = 0`, given `hhecke`.

**Level 37: the equilibrium is cut out by all newforms** (`Level37.lean`). At 37 the space
`S₂(Γ₀(37))` is spanned by the two rational newforms `37a` and `37b`. The corpus has Gross's formula
for `37b` for every `D` with no extra hypothesis (`GrossDefiniteFormula.gross_definite_formula_37b`).

- `eisLine_eq_hyperplane_inf_37`: the equilibrium line is `ψ_a^⊥ ∩ ψ_b^⊥`, with `ψ_a = (0, 1, −1)`
  and `ψ_b = (2, −1, −1)`.
- `emb37_mem_hyperplane_37a`: `e(D) ∈ ψ_a^⊥` for every `D`.
- `emb37_comp_swap`: `e(D) ∘ (1 2) = e(D)`, because `O_B ≅ O_C`.
- `mul_eq_zero_iff_mem_hyperplane_37b`: `L(37b, 1)·L(37b ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ ψ_b^⊥`, for every
  inert `D`, unconditionally.
- `twist_eq_zero_iff_equilibrium_37b`: **`L(37b ⊗ χ_D, 1) = 0 ⟺ e(D)` lies on the equilibrium
  line, for every inert `D`, unconditionally.**
- `mul_eq_zero_iff_mem_hyperplane_37a`: both sides hold for every `D`, since `L(37a, 1) = 0`
  (`S52.L_cusp37a_one`).
- `equilibrium_iff_both_newforms_37`: **`e(D)` is at the equilibrium if and only if
  `L(g, 1)·L(g ⊗ χ_D, 1) = 0` for both newforms `g` of level 37.**
- `twist_eq_zero_37b_m23`, `_m31`, `_m59`: the instances `e(D) = (2, 2, 2)`, from the corpus's
  tables `GrossZagier.embA_eq` and `embC_eq`.

## 4. The unit polygons (`UnitBasic.lean`, `Units{p}.lean`, `Hurwitz24.lean`)

**The shell lemma** (`UnitBasic.lean`).

- `abs_le_of_qf_eq`: a vector with `xᵀ G x = n` lies in the box `|x_i| ≤ b_i` whenever
  `n A_ii < N (b_i + 1)²`. The proof is Cauchy–Schwarz against a column of `G⁻¹`, by
  `Siegel.EvenQuatGram.coord_sq_le`.
- `shell_eq_range`: a shell equals the range of an explicit list, given one finite check over the
  box.

**Thirteen levels.** `Units{p}.lean` covers `p ∈ {11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113,
163, 197}`, 90 classes in all. For every class `i` it proves three things about the corpus lattice
`L{p}_i_i = I_i⁻¹ I_i` with `q = 2·nrd`.

- `shell{p}_{i}`: the units of `O_i` are exactly the explicit list `units{p}_{i}`.
- `ncard_shell{p}_{i}`: **there are `2 w_i` of them**. The corpus has the same count for the unit
  group as `card_units_order{p}`; this is the lattice version.
- `gram{p}_{i}`: **their Gram matrix is the circulant of a segment `(2, −2)`, a square
  `(2, 0, −2, 0)` or a regular hexagon `(2, 1, −1, −2, −1, 1)`**, according as `w_i = 1, 2, 3`.

Every box is `|x_k| ≤ 1`. The counts are:

| `p` | segments | squares | hexagons |
|---|---|---|---|
| 11 | 0 | 1 | 1 |
| 17 | 1 | 0 | 1 |
| 19 | 1 | 1 | 0 |
| 43 | 3 | 1 | 0 |
| 53 | 4 | 0 | 1 |
| 61 | 5 | 0 | 0 |
| 67 | 5 | 1 | 0 |
| 73 | 6 | 0 | 0 |
| 89 | 7 | 0 | 1 |
| 109 | 9 | 0 | 0 |
| 113 | 9 | 0 | 1 |
| 163 | 13 | 1 | 0 |
| 197 | 16 | 0 | 1 |

These counts agree with Eichler's classification: a square exactly when `p ≡ 3 (mod 4)`, and a
hexagon exactly when `p ≡ 2 (mod 3)`.

**`p = 2`, from TauCeti** (`Hurwitz24.lean`). This file uses TauCeti's `hurwitzOrder ⊂ ℍ[ℚ,−1,−1]`.

- `ncard_hurwitzUnits`: `{x ∈ O_H : nrd x = 1}` has **24** elements.
- `natCard_normOne_hurwitzOrder`: TauCeti's `normOne hurwitzOrder` has 24 elements.
- `ncard_neighbours`: **every unit has exactly 8 units at distance 1** (`nrd(u − v) = 1`).
- `neighbours_one`: the neighbours of `1` are the 8 points `(1 ± i ± j ± k)/2`.
- `normForm_cubeVertex_sub`: `nrd` of the difference of two neighbours is the Hamming distance of
  their sign vectors. So the vertex figure of the 24-cell is a cube with edge 1.

The proofs work in doubled integer coordinates (`half`, `unitsZ`) with one `decide` over
`[−2, 2]⁴`. The corpus's `Corners.Integers.hurwitzUnitsEquivSL3` reads the same 24 points as the
group `SL(2, 𝔽₃)`.

## 5. Pure vertices and the mirror (in `Level{p}.lean`)

**Pure vertices.** `vertex_{p}_{D}` states `μ(e(D)) = δ_c`: `e(D)` is supported on one class, so
its point is a vertex of the simplex. At 11, `e(−3) = (0, 2)` and `e(−67) = (0, 2)` lie on the
hexagonal class `c = 1` (`w = 3`), so both are the hexagonal vertex:
`vertex_11_neg_three`, `vertex_11_m67`.

| Level | Pure vertices (`D` at class `c`) |
|---|---|
| 11 | `−4` at 0; `−3`, `−67` at 1 |
| 17 | `−3` at 0; `−7`, `−11` at 1 |
| 19 | `−4` at 0; `−7`, `−11`, `−43` at 1 |
| 67 | `−4` at 0; `−19` at 1 |
| 73 | `−7`, `−43` at 0; `−11` at 1 |
| 89 | `−3` at 0; `−19` at 4; `−43` at 5; `−7` at 7 |
| 109 | `−67` at 0; `−11` at 4; `−19` at 7 |
| 113 | `−3` at 0; `−43` at 1; `−19` at 4; `−67` at 7 |

**The mirror, relative to an explicit permutation.** At 67, 73, 89, 109 and 113 the files define
`mirror{p} : Fin h → Fin h` as data. This is the permutation `σ` with `B(p) = P_σ`, from the
convex-hulls probe. They prove:

- `mirror{p}_involutive`;
- `w{p}_comp_mirror`: `w ∘ σ = w`;
- `emb{p}_comp_mirror_{D}`: **`e(D) ∘ σ = e(D)` for every `D` in the corpus's lists**.

By `fixed_of_comp_eq_of_single`, every pure vertex is a fixed class of `σ`. At 37 the mirror is the
transposition `(1 2)` (`emb37_comp_swap`, for every `D`). The general mirror statement is task T021
and is not attempted here.

## 6. Named hypotheses

| Hypothesis | Where | Statement | Source |
|---|---|---|---|
| `hP : GrossProp64 p latAll{p} hD_fund (grossPoint w{p} (emb{p} D))` | the general-`D` theorems at 11, 17, 19, 67, 73, 89, 109, 113 | Gross's Proposition 6.4 for `c_D`: the height form `Σ_m ⟨c_D, B(m) c_D⟩ qᵐ` has the coefficients of `tr_{p|D| → p}(Θ_K · V_p Θ_K)` | B. Gross, *Heights and the special values of L-series* (1987), Prop. 6.4; discharged per `D` by the corpus's lists; for every `D`, the subject of the open task T022 |
| `hAll` | `twist_eq_zero_iff_equilibrium_{p}_of_forall` | `hP` for every inert `D` | as above |
| `he : emb{p} D ≠ 0` | `twist_eq_zero_iff_simplexPoint_{p}` | `e(D)` is nonzero, so the mass is positive | Eichler's mass formula: `Σ_i e_i(D)/w_i = h(D)·(1 − χ_D(p))/(#O_D^×/2) > 0` for inert `D` |
| `hhecke : IsWeightTwoHeckeSeq 89 (coeff form89_1)` | `Level89Odd.lean` | the coefficients of the theta eigenform `form89_1` form a normalised Hecke sequence | M. Eichler (1955): Brandt eigenvectors give Hecke eigenforms. The corpus has this for `psi89_0` (`isWeightTwoHeckeSeq89`) but not for `psi89_1` |

None of these hypotheses contains its conclusion. Every theorem at level 37, every per-`D`
instance, and all of §4 are unconditional.

## 7. Searches

**Octo** (local database and mathlib):

- "Hurwitz quaternion units 24";
- "Gross point equidistribution simplex equilibrium Eisenstein vector";
- "Brandt eigenvector orthogonal to Eisenstein degree zero";
- "units of maximal order norm one quaternary form count".

Every query returned only mathlib hits (quaternion instances, `stdSimplex`, `E₄`). None of the hits
states any result in this file.

**Greps in TauTrack, TauCeti and the corpus** found the following, and the files use them:

- `Corners.Trace.CuspSpace` (`eisLine`, `cuspSpace`, `massForm`);
- the corpus's `card_units_order{p}`;
- `Siegel.EvenQuatGram.coord_sq_le`;
- TauCeti's `hurwitzOrder`, `mem_hurwitzOrder_iff_exists`, `normOne` and `IsOrder.mem_normOne_iff`;
- `S73.HurwitzCount` and `Corners.Integers.BinaryTetrahedral`;
- `GrossPrime.Agree` (`emb37`, `psi37b`, `gross_formula_37b_uniform`);
- `GrossDefiniteFormula.L_cusp37b_one_ne_zero` and `S52.L_cusp37a_one`.

**Calibration only, not asserted in Lean.** PARI's `ellanalyticrank` agrees with each vanishing
twist above:

- rank 2 for `37b1` at `−23`, `−31`, `−59`, `−87`, `−116`;
- rank 2 for `11a1` at `−47`, `−103`;
- rank 2 for `19a1` at `−23`, `−83`;
- rank 2 for `67a1` at `−83`, `−131`;
- rank 2 for `109a1` at `−59`, `−67`;
- rank 0 at the non-equilibrium `D` checked.

## 8. Open items

**All newforms at `h ≥ 3`, beyond 37 and the rational forms.**

- The equilibrium line is the intersection of the hyperplanes of all newforms. That direction is
  proved abstractly (`eisLine_eq_iInf_hyperplane`), and it is proved with L-values at 37.
- At 67, 73, 89, 109 and 113 the corpus has Brandt eigenvectors and Gross formulas only for the
  rational newforms. `gross_formula` takes `ψ : Fin h → ℤ` and a newform with rational
  coefficients.
- The newforms with coefficients in a larger field are missing. Examples are the two Galois
  orbits of dimension 2 at 67 and the orbit of dimension 5 at 89.
- For those forms the statement needs Brandt eigenvectors over a number field and Gross's formula
  with `ψ` and `ψ̄`. Neither exists in the corpus.

**`hhecke` at 89.** The corpus proves `IsWeightTwoHeckeSeq` for `psi89_0` only. The same
certificate pipeline (`kerCert`, `heckeThetaRel89`) applied to `psi89_1` would discharge it.

**Mirror at 43 and 53.** The only `D` the corpus lists there are the corner `D` in
`Corners/Twists`, which is not built in this worktree.

**163 and 197** have no per-`D` lists in `GrossPrime`.

**The general mirror** (`ψ_E ∘ σ = a_p ψ_E` and `e(D) ∘ σ = e(D)` for all `D`) is task T021.

**Ratios between `D`** of L-values and of Ш are lane/amplitude-sha.

## 9. Build and axioms

- Every module was built separately with `lake build TauTrack.Corners.Simplex.<M>` under a 6 GB
  memory cap, with `LEAN_NUM_THREADS=2`.
- Peak resident memory of a single `lean` process was 5.86 GB (`Level89Odd`, `Level37`). Most of
  this is the mapped imports; the elaboration time of each file is under 4 s.
- The `decide +kernel` calls are one per shell and one per Gram matrix, each over a box `[−1, 1]⁴`
  or a 6 × 6 matrix.
- `#print axioms` on `Q11.twist_eq_zero_iff_equilibrium_11`, `Q11.vertex_11_m67`,
  `Q37.equilibrium_iff_both_newforms_37`, `Q37.twist_eq_zero_iff_equilibrium_37b`,
  `Q37.twist_eq_zero_37b_m23`, `Q11.shell11_1`, `Q11.gram11_1`, `Q197.gram197_0`,
  `Hurwitz.ncard_neighbours`, `Hurwitz.natCard_normOne_hurwitzOrder`, `Hurwitz.neighbours_one` and
  `Hurwitz.normForm_cubeVertex_sub` gives `[propext, Classical.choice, Quot.sound]`.
- There is no `sorry`, `axiom` or `native_decide`.

**Classical links.**

- B. Gross (1987), Prop. 6.4 and §§11–12.
- J.-L. Waldspurger (1981), for the vanishing criterion as a statement about toric periods.
- W. Duke (1988) and P. Michel (2004), for the equidistribution of `μ(e(D))` toward `μ₀`, which is
  the large-`|D|` counterpart of the equilibrium statements here.
- M. Eichler (1955), for Brandt matrices, unit counts and the mass formula.
- H. S. M. Coxeter, *Regular Polytopes* (1948), for the 24-cell.

No novelty is claimed.
