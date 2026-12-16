# Corners: Eichler's trace formula, equilibrium, fluctuations and torsion in Lean

This report covers the Lean files under `tau-track/TauTrack/Corners/Trace/` and the scripts under
`scripts/numerics/corners/trace/`. They make theorems of the picture in STRUCTURES 1.327 and
`docs/CORNERS-PROGRAMME.md` §1–§4, which `scripts/numerics/corners/equilibrium/partition_function.py`
checked numerically.

Fix a prime `p`, the quaternion algebra ramified at `p` and `∞`, its `h` classes of maximal orders
`O_i`, `|O_i^×| = 2w_i`, and the Brandt matrices `B(m)_ij = r_ij(2m)/(2w_j)`.

## 1. Eichler's trace formula at thirteen levels

**Statement.** For each TernarySplit level `p ∈ {11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197}`
and every `1 ≤ m ≤ 120` prime to `p`, `trace_brandt{p}` (`Level{p}.lean`) proves

  `tr B(m) = (p − 1)/12 · [m = □] + ½ Σ_{s ∈ ℤ, s² < 4m} H_p(4m − s²)`.

This is Eichler 1955 and 1973. The shape count is

  `H_p(N) = Σ_{f² ∣ N, p² ∤ N/f²} h(d) · w(d) · (1 − (d/p))`, with `d = −N/f²`.

The ingredients are defined in `Shapes.lean`:

- `shapeCount` is `H_p`.
- `classNo` is `h(d)`.
- `cornerWeight` is `w(d)`: `½` at `d = −4`, `⅓` at `d = −3`, and `1` otherwise.
- The symbol `(d/p)` is the Jacobi symbol.

`shapeSide_eq` writes the right-hand side out with the weights `½` and `⅓` visible.

**How `H_p` connects to class numbers.**

- `hurwitzClassNumber_eq_sum` is Hurwitz's relation `H(N) = Σ_{f² ∣ N} h(−N/f²) w(−N/f²)`, from TauCeti's `hurwitzClassNumber_eq_sum_card_primitiveReducedForms`.
- `shapeCount_eq_of_not_dvd` gives `H_p(N) = (1 − (−N/p)) H(N)` when `p² ∤ N`, where `H` is TauCeti's `hurwitzClassNumber`.
- `shapeCount_eq_of_dvd` gives `H_p(N) = H_p(N/p²)` when `p² ∣ N`.
- `shapeSide_eq_hurwitz` restates the shape side in terms of `H`; it applies whenever no `4m − s²` is divisible by `p²`, in particular for `4m < p²`.
- `ClassGroup.lean` proves `classNo n = #Pic(O_{−n})` and `h·w = 2#Pic/#O^×`, through TauCeti's `nat_card_pic`. So the corner weights are `2/#O^×` for `ℤ[i]` and `ℤ[ρ]`.

**How the proof is assembled.**

1. *Diagonal entries.* `r2_diag{p}` (`Theta{p}.lean`) gives `r_ii(2m)` for `m ≤ 120`. Each comes from a zero-import box certificate `Raw/D{p}_{i}.lean`, evaluated by `decide +kernel` in slices and assembled by the generic lemmas in `Raw/Assemble.lean`.
2. *Hurwitz class numbers.* `HurwitzFast.lean` lists the reduced forms by `(a, b)`. `mem_redList` proves the list contains exactly TauCeti's `reducedForms`, and `hurwitzClassNumber_eq_fastH6` follows. `HurwitzTable.lean` then proves `6H(N)` for `N ≤ 480`.
3. *Integer form.* `TraceCheck.lean` proves `shapeSide_eq_shapeSide12` (for `p ≥ 5`, `m ≤ 120`), using Euler's criterion for the symbol (`jacobiSym_eq_eulerSym`). It also proves `sum_div_eq_trace12`. The two integer sides are compared by `decide +kernel`, in blocks of 30 values of `m`.

**Coefficients of the curves.** `CuspTrace.lean`, `coeff{p}_eq_shapes` at `p = 11, 17, 19`, gives the curves' coefficients as shapes minus equilibrium:

  `a_m(E) = (p − 1)/12 · [m = □] + ½ Σ H_p(4m − s²) − σ(m)`, for `1 ≤ m ≤ 120` prime to `p`.

The proof uses `trace_brandt{p}_eq_sigma_add`, `tr B(m) = σ_p(m) + a_m(E)` for all `m ≥ 1`. That follows from the constant eigenvector together with the corpus eigenvector `brandt{p}_mulVec_LFunction{p}_0`.

**Cusp-hyperplane traces.** `CuspHyperplane.lean`, `hyperTrace{p}_eq` at all thirteen levels, proves that the trace of `B(m)` on the cusp hyperplane `{v : Σ v_i/w_i = 0}` equals `shapeSide p m − σ(m)`. It rests on the general `trace_eq_add_cuspTrace` (`CuspSpace.lean`), `tr B = λ + tr(B | cusp hyperplane)`.

The trace on the hyperplane is `Σ_f a_m(f)` over the newforms `f` of level `p`. That identification is Eichler 1973 and Jacquet–Langlands, and these files do not use it. At 11, 17 and 19 the corpus identification makes it `a_m(E)`.

## 2. The general trace formula: classical inputs (searched 16 Dec 2026)

**Route.** The standard proof writes `tr B(m) = Σ_i #{x ∈ O_i : nrd x = m}/|O_i^×|` and sorts the `x` by their trace `s`.

- When `s² = 4m`, the `x` are scalars. Their contribution is the mass `(p − 1)/24` times `2`.
- Otherwise `ℤ[x]` is an order of discriminant `s² − 4m`. It lies in exactly one optimally embedded order `O_d`, with `d = (s² − 4m)/f²`.

**What the route needs, and whether it exists.**

1. *Minimal polynomials of norm-`m` elements.*
   - Exists in the corpus: `GrossZagier/Embeddings.lean`. `root_iff` characterises the roots of `X² − DX + (D² − D)/4`, and `ncard_embSet_eq` counts embeddings by Gross's ternary form.
   - Missing: the saturation of `ℤ[x]` in `O_i`, that is, the optimal order.
2. *Eichler's optimal embedding theorem.* `Σ_i m(O_d, O_i)/|O_i^×| = h(d)/|O_d^×| · (1 − (d/p))` for `d` of conductor prime to `p`. This needs three things, none of which are in Mathlib, TauCeti or TauTrack:
   - the free action of `Pic(O_d)` on optimal embeddings across the classes;
   - local embedding numbers (`1` at `ℓ ≠ p`, and `1 − (d/p)` at `p` for the maximal order of the division algebra);
   - the adelic class-set bookkeeping.
3. *Class numbers of quadratic orders as Picard groups.* Exists: TauCeti `nat_card_pic` and `sum_reducedFormWeight_primitiveReducedForms_eq_card_pic_div_card_units`, linked in `ClassGroup.lean`.
4. *Mass formula.* Exists: corpus `MassFormula.ClassList.mass`.

**Search listing.**

- *octo, mathlib corpus v4.37.0-rc1.* Five queries:
  - "optimal embedding of a quadratic order into a quaternion order"
  - "Eichler trace formula for Brandt matrices"
  - "Hurwitz class number relation sum over t of H(4n − t²)"
  - "maximal order in a definite quaternion algebra unit group mass formula"
  - "class number of an imaginary quadratic order of conductor f"

  None returned a relevant hit. The nearest hits were `OrderIso.toOrderEmbedding`, `Algebra.traceMatrix_apply`, `HurwitzZeta.hasSum_int_evenKernel`, `QuaternionGroup.orderOf_xa` and `NumberField.classNumber`.
- *grep of TauCeti `TauCeti/`.*
  - `optimal embedding|OptimalEmbedding`: no files.
  - `TauCeti/NumberTheory/Quaternion/`: contains `Order/{Basic,Hurwitz,Units}`, `Ramification/{Basic,Discriminant,Examples}` and `Fuchsian/`. Nothing on embeddings or Brandt matrices.
  - `ModularForms/LevelOne/TraceFormula/`: Eichler–Selberg for `T_n` on `S_k(SL₂(ℤ))`, `k ≥ 4`, by Popa–Zagier (`EichlerSelberg.lean`, `Formula.lean`). This is level one only; there is no prime level and no weight 2.
- *grep of TauTrack.*
  - `optimal embedding`: only `GrossZagier/*`. These are embedding counts by ternary forms at 11 and 37, not Eichler's theorem.
  - There is no general Brandt trace formula outside `Corners/`.

**Conclusion.** The general formula for an arbitrary `ClassList` needs items 1 (saturation) and 2. Those are a construction project: optimal embeddings, `Pic(O_d)`-torsors, and local embedding numbers. The present files prove the formula level by level, through `M = 120`. Raising `M` costs about `0.25 MB` of kernel memory per box point of the theta certificates, and the Hurwitz table must extend to `4M`.

## 3. Equilibrium and fluctuations

**General theorems** (`Equilibrium.lean`, `CuspSpace.lean`):

- `sum_div_eq_zero_of_eigen`, over any field: assume `w_j B_ij = w_i B_ji` and constant row sums `λ`. Then every eigenvector `ψ` for an eigenvalue `μ ≠ λ` has `Σ ψ_i/w_i = 0`.
- `trace_fin_two_of_eigen` handles the case of two classes.
- `sum_div_mul_eq_of_row_sum` gives `Σ_{i,j} r_ij/(w_i w_j) = 2σ · Σ 1/w_i`.
- `ClassList.sum_inv_r2_one` gives `Σ_i 1/r_ii(2) = (p − 1)/24` for every `ClassList`. Here `r_ii(2)`, the number of norm-one vectors of `O_i` (its kissing number), equals `#O_i^×` (`card_units_eq_r2_one`). So Eichler's mass formula is a sum of inverse kissing numbers.

**Instances** (`Equilibria.lean`):

- `weightedTheta{p}`, at all thirteen levels: `Σ_{i,j} r_ij(2m)/(w_i w_j) = 2σ_p(m)(p − 1)/12` for `m ≠ 0`. The `1/w`-weighted theta average is the weight-2 Eisenstein series, the Siegel–Weil formula in this setting.
- `fluct{p}`, at 11, 17, 19, 73, 89 and 113: `Σ_i φ_i/w_i = 0` for the corpus curve eigenvector `φ = w·ψ`, from the general theorem at `m = 2`.

## 4. Torsion is the precision of the fluctuation

`Torsion.lean` proves the general lemma `exists_const_dvd_iff`: an integer vector `v` is constant modulo `t` exactly when `t ∣ gcd_i (v_i − v_0)`.

For the six curves it proves:

- `torsion_precision{p}`: the integer eigenvector `psiE{p}` (equal to `phi{p}_0`, which is `±ψ_E` of the table) is constant modulo `t` if and only if `t ∣ #E(ℚ)_tors`. So `#E(ℚ)_tors` is the exact precision.
- `card_torsion{p}_dvd_num`: `#E(ℚ)_tors ∣ num((p − 1)/12)`.

This is Mazur's Eisenstein congruence (1977), seen on the definite side.

| `p` | curve | `#E(ℚ)_tors` | source | `num((p − 1)/12)` |
|---|---|---|---|---|
| 11 | 11a (`curve11a2`) | 5 | `S48.card_torsion_curve11a2` | 5 |
| 17 | 17a1 | 4 | `GenusOneBSD.card_torsion_E17Q` | 4 |
| 19 | 19a1 | 3 | `GenusOneBSD.card_torsion_E19Q` | 3 |
| 73 | 73a1 | 2 | `Level73.card_torsion_E73Q` | 6 |
| 89 | `[1,1,0,−1,0]` | 2 | `NeumannSetzer.card_torsion_nsE2` (`k = 1`) | 22 |
| 113 | 113a2 `[1,1,1,−2,−2]` | 2 | `card_torsion113` (new: `#E(𝔽₃) = 2`, point `(−1, 0)`) | 28 |

## 5. Axioms, memory, scripts

**Axioms.** `#print axioms` was run on 78 headline theorems. Every one prints `[propext, Classical.choice, Quot.sound]`. They are:

- `trace_brandt{p}`, `weightedTheta{p}` and `hyperTrace{p}_eq` at the thirteen levels;
- `fluct{p}`, `torsion_precision{p}` and `card_torsion{p}_dvd_num` at the six curve levels;
- `coeff{11,17,19}_eq_shapes`;
- the general theorems above, together with `shapeCount_eq_of_not_dvd`, `shapeCount_eq_of_dvd`, `hurwitzClassNumber_eq_sum`, `jacobiSym_eq_eulerSym`, `hurwitzClassNumber_eq_fastH`, `hurwitzClassNumber_eq_hTab6`, `shapeSide_eq_shapeSide12`, `classNo_eq_card_pic` and `card_torsion113`.

The new files contain no `sorry`, `axiom` or `native_decide`.

**Memory.** Every build ran under a 6 GB cap, one module at a time.

- The highest cgroup peak was 1.9 GB (`Level89`).
- The raw theta certificates peaked at 1.1 GB or less.
- `HurwitzTable` took 18 s.

**Scripts.** Both run with exact asserts only.

- `gen_theta_diag.py` checks the box histograms against PARI's `qfrep` and `r_ii(2) = 2w_i`. It reports 1,419,812 box points over 13 levels.
- `gen_trace.py` checks:
  - `6H(N)` three ways for `N ≤ 480`: `qfbhclassno`, the sum over orders, and the `(a, b)` enumeration;
  - `shapeCount6 = 6H_p`, taken over orders of conductor prime to `p`;
  - `12 tr B(m) = shapeSide12` for 1527 pairs `(p, m)`;
  - the mass formula at every level.

## 6. Open

1. **The general trace formula.** It needs saturation of `ℤ[x]` in `O_i` and Eichler's optimal embedding theorem (§2). Neither is in the libraries searched.
2. **Hyperplane trace versus newforms at levels with more than one newform.** Identifying `tr(B(m) | cusp)` with `Σ_f a_m(f)` needs the Hecke-module isomorphism of Eichler 1973 and Jacquet–Langlands. The corpus has eigenvector identifications only for rational curves.
3. **Torsion in general.** `ψ_E ≡ const mod #E(ℚ)_tors` and `#E(ℚ)_tors ∣ num((p − 1)/12)` are proved at the six curves only. The general statement is Mazur's theorem on the Eisenstein ideal.
4. **Larger `M`.** This means new theta certificates and a longer Hurwitz table, using the same generators.
5. **`m` divisible by `p`.** Not treated. There `B(p)` is the Atkin–Lehner involution.

References:

- M. Eichler, *Zur Zahlentheorie der Quaternionen-Algebren* (1955).
- M. Eichler, *The basis problem for modular forms and the traces of the Hecke operators* (1973).
- A. Hurwitz (1885), on the class number relations.
- B. Mazur, *Modular curves and the Eisenstein ideal* (1977).
- B. Gross, *Heights and the special values of L-series* (1987).
- H. Jacquet and R. Langlands, *Automorphic forms on GL(2)* (1970).
- C. L. Siegel (1935) and A. Weil (1965), the Siegel–Weil formula.
- J. Voight, *Quaternion Algebras* (2021).

No novelty is claimed.
