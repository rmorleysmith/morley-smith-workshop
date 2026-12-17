# Corners: the orbit forms are newforms, in Lean

This report covers the next round of `tau-track/TauTrack/Corners/Simplex/`: the modules
`HeckeCoeff.lean`, `HeckeField.lean`, `Row{p}.lean` with `Raw/R{p}_{j}.lean`,
`Hecke{43,53,67,73,89,109,113}.lean` and `Hecke89Odd.lean`. It also covers the scripts
`scripts/numerics/convex_hulls/hecke_tables.py`, `gen_theta_row.py` and `gen_hecke_levels.py`.
The previous round is `docs/CORNERS-SIMPLEX-2.md` (STRUCTURES 1.345), whose notation is used
unchanged: `ψ(α) = Σ_k α^k v_k` is the orbit eigenvector at a root `α` of the Hecke polynomial `P`,
`φ_j = w_j ψ(α)_j`, and `orbitForm … α` (`orbForm{p}_k m` at the root `m`) is its normalised theta
series.

The aim was to replace the classical facts behind the named hypothesis `GrossFormulaReal` by Lean
proofs, so that Gross's formula for a newform with irrational Hecke field is the only input left at
these levels. The facts were:

1. `ψ(α)` spans the `a_{m₀}(α)`-eigenspace of a Brandt matrix `B(m₀)`;
2. hence, the Brandt matrices commuting, `ψ(α)` is an eigenvector of every `B(m)`;
3. hence the normalised theta series of `ψ(α)` is the newform with Hecke eigenvalues `a_ℓ(α)`.

All three are now theorems at every orbit and every root at the seven levels of 1.345, and
(3) also for the second rational newform `form89_1` at 89.

## 0. Summary

| `p` | `m₀` | row `i₀` | `S` | `M` | box points (evaluated) | orbits | headline theorems |
|---|---|---|---|---|---|---|---|
| 43 | 2 | 2 | 8 | 49 | 19 410 (10 565) | `y² − 2` | `orbHecke43_1` |
| 53 | 2 | 3 | 10 | 63 | 29 575 (15 988) | `y³ − y² − 3y + 1` | `orbHecke53_1` |
| 67 | 2 | 4 | 12 | 121 | 97 224 (51 704) | `y² − y − 1` (twice) | `orbHecke67_1`, `orbHecke67_2` |
| 73 | 2 | 2 | 13 | 132 | 107 044 (56 636) | `y² − y − 3`, `y² − y − 1` | `orbHecke73_1`, `orbHecke73_2` |
| 89 | 2 | 2 | 16 | 195 | 264 386 (139 062) | quintic; `psi89_1` | `orbHecke89_2`, `isWeightTwoHeckeSeq_form89_1` |
| 109 | 2 | 3 | 19 | 306 | 538 333 (281 059) | cubic, quartic | `orbHecke109_1`, `orbHecke109_2` |
| 113 | 3 | 8 | 20 | 361 | 875 842 (456 246) | `y² − 3`, two cubics | `orbHecke113_1`, `orbHecke113_2`, `orbHecke113_3` |

- `m₀` is the prime of the corpus's `CommCheck` (`commCheck{p} : thetaData{p}.CommCheck m₀`).
- `S` exceeds Sturm's bound `⌊2(p + 1)/12⌋` of `S₂(Γ₀(p))`.
- `M = max{q·i : q < S prime, i < S}` is the depth of the theta row that the Hecke relations
  below `S` need.
- "Box points" counts the box of `BoxSliceBridge.agree_thetaZ_of_boxPowP` over the `h` lattices
  `L_{i₀ j}`; "evaluated" is the even-halved count that the kernel evaluates.

For every orbit `k` of degree `d > 1` and every root `m : Fin d`, `Hecke{p}.lean` proves:

- `orbLine{p}_k m`: **the `a_{m₀}(α)`-eigenspace of `B(m₀)` over `ℝ` is the line of `φ(α)`**;
- `orbAll{p}_k m ℓ`: **`φ(α)` is an eigenvector of `B(ℓ)` for every `ℓ`**;
- `coeff_orbForm{p}_k m`: the coefficients of `orbForm{p}_k m` up to `q^M`, as explicit elements
  of `ℤ[α]` (the table `orbTab{p}_k`, equal to PARI's `mfcoefs`);
- `orbNewform{p}_k m : Newform p 2`, with `coe_orbNewform{p}_k : ⇑(orbNewform{p}_k m).toCuspForm =
  ⇑(orbForm{p}_k m)` and trivial character: **the orbit form is a TauCeti newform**;
- `orbHecke{p}_k m`: **`IsWeightTwoHeckeSeq p` for the coefficients of `orbForm{p}_k m`**.

## 1. The generic layer

### `HeckeCoeff.lean`: newforms from complex coefficients

`BSDLadder.PrimeLevelNewform.TableEigen` turns a cusp form on `Γ₀(N)`, `N` prime, with an integer
table satisfying the Hecke relations below Sturm's bound into a TauCeti `Newform N 2`. The integers
enter only through their images in `ℂ`. `CoeffEigen N` states the same datum for the coefficients
`c(m) = a_m(f) ∈ ℂ` themselves:

- `f`, `S` with `⌊2(N + 1)/12⌋ < S ≤ N` and `2 < S`, `c(1) = 1`;
- `hecke`: `c(qi) + [q ∣ i]·q·c(i/q) = c(q)·c(i)` for primes `q < S` and `i < S`.

The proofs are those of `TableEigen`, read on `c`:

- `heckeT_prime`: Sturm's bound gives `T_q f = c(q) f` for the primes `q < S`;
- `eq_smul_fχ_of_eigen`: multiplicity one for their joint eigenspace (`Newform389.eq_of_rec`);
- `heckeGen_fχ_eq_smul`: every Hecke generator preserves it (TauCeti's Atkin–Lehner
  anti-involution);
- `fχ_mem_cuspFormsNew`: newness, from `S₂(SL₂(ℤ)) = 0`;
- `newform`, `coe_newform`, `newform_χ`, `isWeightTwoHeckeSeq` (through
  `GrossPrime.isWeightTwoHeckeSeq_of_newform`).

### `HeckeField.lean`: certificates over `ℤ[α]`

**Coordinates.** Write `P` monic of degree `d + 1`, with `α^{d+1} = Σ_t p_t α^t` (`IsRootK p α`).
Elements of `ℤ[α]` are integer vectors in the basis `1, α, …, α^d`:

- `evalK c α = Σ_t c_t α^t` (and `psiAt v α j = evalK (v · j) α` by definition);
- `mulX` is multiplication by `α`, `powK p k` gives the coordinates of `α^k`, and
  `structK p a b = powK p (a + b)` gives the structure constants;
- `mulK p c c'` is the product.

`evalK_mulK` proves `evalK (mulK p c c') α = evalK c α · evalK c' α` from `IsRootK` alone, by
`evalK_powK`. Every identity in `ℤ[α]` below is therefore one integer check (`decide +kernel`),
valid at every root of `P` at once.

**The eigenline (fact 1).**

- `EigRowsK p R w v ac` states `Σ_j r_{kj}(2m₀) ψ_j(y) = 2 w_k ψ_k(y) a(y)` for every row `k`, in
  coordinates.
- `bQ_eigen_of_eigRowsK` turns it into `B(m₀) φ(α) = a(α) φ(α)` over `ℝ`.
- `LineCertK p (eigNK R w ac) C dd v a₀` is a line certificate:
  `Σ_k C_{ik}(y) N_{kj}(y) = dd (δ_{ij} ψ_{a₀}(y) − δ_{j a₀} ψ_i(y))` with
  `N_{kj}(y) = r_{kj}(2m₀) − 2 w_k a(y) δ_{kj}`.
- `psiAt_mul_eq_of_lineCertK` and `eigenline_of_lineCertK`: given `dd ≠ 0` and `ψ_{a₀}(α) ≠ 0`,
  every real solution of `B(m₀) x = a(α) x` is a multiple of `φ(α)`.

The certificate `C` is the solution over `K` of `Nᵀ Cᵢᵀ = (ψ_{a₀} eᵢ − ψ_i e_{a₀})` (PARI's
`matinverseimage`), cleared of denominators. This is the `(h − 1)`-minor argument of the task
statement in a form that needs no determinant: `dd` is the common denominator.

**Every `B(m)` (fact 2).** `exists_bQ_mulVec_eq_smul` takes
`ThetaBrandtData.commute_bQ hN hcomm m : Commute (B(m₀)) (B(m))` (from the finite `CommCheck m₀`)
and maps it to `ℝ`. Then `B(m) φ` lies in the `a(α)`-eigenspace of `B(m₀)`, which is the line of
`φ`.

**The coefficients and the Hecke relations (fact 3).**

- `coeff_orbitForm_eq_of_row`: if `φ(α)` is an eigenvector of `B(m)`, the coefficient `m` of the
  orbit form can be read on any row `i₀` with `ψ_{i₀}(α) ≠ 0`:
  `Σ_j r_{i₀ j}(2m) ψ_j(α) = 2 w_{i₀} ψ_{i₀}(α) A_m(α)` gives `a_m = A_m(α)`.
- `RowsK` states these rows for `m ≤ M` in coordinates.
- `rowsL` checks them in one pass over the theta lists and the table; `rowsK_of_rowsL` is its
  correctness. A direct `decide` on `RowsK` searches the lists with `List.getD`, at a cost
  quadratic in `M`: at 113 a test file holding only that check was stopped by the 6 GB cap. With
  the one-pass check the whole of `Hecke113.lean` builds at 2.6 GB.
- `rows_of_rowsK`: the rows over `ℝ`, given `r2 (L i₀ j) m = (r j).getD m 0`.
- `psiAt_ne_zero_of_inv`: `ψ_{i₀}(α) ≠ 0` from `ψ_{i₀}(y) u(y) = c ≠ 0` in coordinates.
- `HeckeK p A ps S`: the Hecke relations at the primes `ps` below `S`, in coordinates.
- `coeffEigenOrbit`: from all of the above, **the orbit form as a `CoeffEigen N`**, hence a
  newform with `IsWeightTwoHeckeSeq N`.

## 2. The theta rows (`gen_theta_row.py`, `Row{p}.lean`)

One row `i₀` of the Brandt theta table suffices, because of fact 2: the coefficient `m` of the
orbit form equals `(B(m) φ)_{i₀}/φ_{i₀}` for any row `i₀`. `hecke_tables.py` picks the row with the
fewest box points among those with `ψ_{i₀}(y)` a unit of `K` for every orbit at the level. At 89,
row 2 also serves `form89_1`, whose `a₀` is 2.

`gen_theta_row.py p i₀ M`:

- computes `r_{i₀ j}(2m)`, `m ≤ M`, by enumeration over the box and by PARI's `qfrep`, and asserts
  that the two agree;
- asserts `r_{i₀ j}(2) = 2 w_j [i₀ = j]`;
- emits one zero-import module per `j`, `Raw/R{p}_{j}.lean`. Each holds the packed histogram,
  split into even-halved `a`-slices of about 4000 box points (one `decide +kernel` each), joined by
  `Corners.Trace.Raw.Assemble`;
- emits the bridge `Row{p}.lean`, with `agreeR{p}_j : AgreeTo M (thetaZ (latAll{p} i₀ j)) …` and
  `r2_row{p} : r2 (latAll{p} i₀ j) m = (shR{p} j).getD m 0` for `m ≤ M`.

In the clean build the largest raw module took 23 s and 0.90 GB (level 113).

## 3. The levels (`gen_hecke_levels.py`, `Hecke{p}.lean`)

`hecke_tables.py` computes the data of each orbit exactly over `K = ℚ[y]/(P)` and asserts:

- the coefficients `a_m(y)`, `m ≤ M`, read on row `i₀`, equal PARI's `mfcoefs` of the eigenform;
- they lie in `ℤ[y]` (common denominator 1 at every orbit);
- the Hecke relations below `S` hold in `K`;
- the line certificate holds in `K`;
- the inverse certificate for `ψ_{i₀}` holds;
- `m₀` is a line prime of the orbit.

`gen_hecke_levels.py` writes the Lean file. Each orbit contributes:

- `orbP`, `orbRootK`: `α^d = Σ p_t α^t` at every root (from `orbRoots{p}_k_eq` of 1.345);
- `orbAc`, `orbAc_eq`: `a_{m₀}` in coordinates, equal to `orbA{p}_k_{m₀}` of 1.345;
- `orbRowsK`, `orbCert`: the eigen-rows and the line certificate (`decide +kernel`);
- `orbLine`, `orbAll`;
- `orbTab`, `orbAm`, `orbRowsTab`, `orbHeckeTab`, `orbInv`, `orbInvCert`, `orbI0`;
- `coeff_orbForm`, `orbCE`, `orbNewform`, `coe_orbNewform`, `orbNewform_χ`, `orbHecke`.

The line certificates have `dd` between 4 and 3 450 642 (the cubic `y³ − y² − 2y + 1` at 113, whose
largest coordinate in `C` is 9 170 067).

## 4. Level 89: `form89_1` (`Hecke89Odd.lean`)

`form89_1 = thetaData89.eigenForm prime_89 psi89_1 sum_psi89_1 2` has coefficients `lam89_1 m`.

- `lam89_1_eq_row`: `λ_m = (r_{2 2}(2m) − r_{2 3}(2m))/2` for `m ≤ 195`, from `Row89`.
- `heckeTab89odd`: the Hecke relations below `S = 16` on `2λ_m`, one integer check.
- `coeffEigen89odd`, `isWeightTwoHeckeSeq_form89_1`: **the coefficients of `form89_1` form a
  normalised Hecke sequence of level 89**. This discharges the hypothesis `hhecke` of
  `Level89Odd` (STRUCTURES 1.339).
- `gross_formula_89_form89_1`: Gross's formula for `form89_1`, with the corpus's inputs only
  (`Level89Odd.gross_formula_89_odd` with `hhecke` discharged).
- `mul_eq_zero_iff_mem_hyperplane_89_form89_1`: `L(g, 1) L(g ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ psi89_1^⊥`.
- `mul_eq_zero_89_form89_1_<D>` for `D ∈ {−3, −7, −19, −23, −31, −43, −59, −83, −103, −127}`:
  **`L(g, 1) L(g ⊗ χ_D, 1) = 0`, `g = form89_1`, with no hypothesis**. These are
  `Level89Odd.mul_eq_zero_89_odd_<D>` with `hhecke` discharged. Their other inputs are already
  theorems: Gross's Proposition 6.4 for these `D` (`GrossPrime/Q89GrossSmall.lean`,
  `GrossPrime/Q89GrossPrimeD.lean`), and `e(D) ∘ σ = e(D)` against the odd vector `psi89_1`
  (`emb89_comp_mirror_<D>`, `Level89.lean`).
- `mem_eisLine_iff_L_89`: **`e(D)` lies on the equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for
  each of the seven newforms `g` of level 89** (`cusp89`, `form89_1` and the five `orbForm89_2 m`),
  without the mirror. Its named hypotheses are `hP` (Gross's
  Proposition 6.4 for `c_D`) and `GrossFormulaReal` for the five conjugates of the quintic orbit.

## 5. The restated hypothesis

At each of the seven levels, `GrossFormulaReal (orbForm{p}_k m) …` is now applied to a form that is
proved to be a TauCeti newform of level `p` with trivial character (`orbNewform{p}_k`,
`coe_orbNewform{p}_k`), whose Hecke eigenvalues are `a_ℓ(α)` (`orbAm{p}_k`, `orbHecke{p}_k`). The
statement assumed is Gross's formula for that newform (B. Gross, *Heights and the special values of
L-series*, 1987, Prop. 11.2 and Cor. 11.6), and nothing else.

- The doc comment of `GrossFormulaReal` in `Orbit.lean` is updated to say this (a doc-only edit).
- The statements of 1.345 (`mem_eisLine_iff_L_{p}`, `mem_eisLine_iff_L_of_mirror_{p}`,
  `L_one_ne_zero_orb…`, `twist_eq_zero_orb…`) are unchanged; their hypotheses now concern proved
  newforms.

## 6. Departures from the task statement

- **`m₀ = 2`, not 3, at six of the seven levels.** The corpus's `CommCheck` is at `m₀ = 2` at 43,
  53, 67, 73, 89 and 109, and at `m₀ = 3` at 113. Using the same `m₀` for the eigenline lets
  `commute_bQ` apply directly, so neither the cyclic route nor `commute_bQ_of_cyclic` is needed.
  `hecke_tables.py` asserts that `m₀` is a line prime of every orbit. At 113 the orbit `y² − 3` has
  line primes 3, 5 and 11, not 2, which matches the corpus's `m₀ = 3` there.
- **The depth is `M`, not Sturm's bound.** Sturm's bound `⌊(p + 1)/6⌋` (12 at 73, 19 at 113) fixes
  `S`. The Hecke relations below `S` then involve `a_{qi}` for primes `q < S` and `i < S`, up to
  `M = 132` at 73 and `M = 361` at 113. One row of theta series to depth `M` is enough (§2), and
  the kernel checks each `a`-slice of about 4000 box points separately.
- **Levels 43, 53 and 109 are included.** With the generic layer in place they cost one theta row
  each, and the restated `GrossFormulaReal` then holds uniformly at all seven levels.

## 7. Open items, with the reason each stopped

- **Gross's formula for an irrational newform (`GrossFormulaReal`)** stays a named hypothesis. The
  corpus proves Gross's formula in `GrossPrime.gross_formula_of_orth` for a rational eigenvector:
  `ψ : ι → ℚ`, the pairing `wpair` over `ℚ`, `heightForm L c x` for rational `c, x`, and the
  orthogonality step `petersson_heightForm_eq_zero` with a line certificate over `ℚ`. For `ψ(α)`
  with irrational entries, these steps need the height form and Eichler's identity with real
  coefficients, or a Galois-trace form over `ℚ`. The task leaves this as the one remaining input,
  and it was not attempted this round.
- **`GrossProp64`** (Gross's Proposition 6.4 for `c_D`) is unchanged from 1.345: it is proved
  for the listed `D` (`prop64_{p}_<D>`) and is a hypothesis for general `D`.
- **The general mirror** (`e(D) ∘ σ = e(D)` for all `D`) is still proved only per listed `D`
  (task T021).

## 8. Build and memory

Every build ran under `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0`, one module
per call, from `tau-track/`. Peak memory is the scope's `memory.peak`.

Clean build of every module of this round and of the modules of 1.345 downstream of the
doc-comment edit in `Orbit.lean`, one module per call, in dependency order (683 s in all):

| module | time | peak |
|---|---|---|
| `Raw/R{p}_{j}` (48 modules) | 2–23 s | 0.37–0.90 GB |
| `Row{p}` (7 modules) | 6–7 s | 0.92–0.94 GB |
| `HeckeCoeff`, `HeckeField` | 6 s, 8 s | 0.91 GB, 1.05 GB |
| `Hecke43`, `Hecke53`, `Hecke67`, `Hecke73` | 8–9 s each | 1.03–1.25 GB |
| `Hecke89` | 21 s | 3.20 GB |
| `Hecke109` | 28 s | 2.99 GB |
| `Hecke113` | 32 s | 2.60 GB |
| `Hecke89Odd` | 7 s | 1.09 GB |
| `Orbit`, `Orbits{p}`, `Mirror43`, `Mirror53` (rebuilt) | 4–10 s each | 0.34–1.28 GB |

Apart from the stopped `getD` test at 113 (§1), the highest peak of any build call in the round was
4.52 GB (the first build of `Hecke109`, 123 s).
The new files hold 912 theorems (398 of them private slice histograms) and 575 definitions in
65 files.

Regenerating every generated file (`gen_theta_row.py`, `gen_hecke_levels.py`, all seven levels)
reproduces them byte for byte, and `hecke_tables.py` passes at all seven levels.

## 9. Axioms

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of the following 103
declarations:

- the generic layer: `CoeffEigen.isWeightTwoHeckeSeq`, `CoeffEigen.newform`, `evalK_mulK`,
  `eigenline_of_lineCertK`, `exists_bQ_mulVec_eq_smul`, `coeff_orbitForm_eq_of_row`,
  `rowsK_of_rowsL`, `rows_of_rowsK`, `coeffEigenOrbit`;
- `r2_row{p}` at the seven levels;
- for each of the twelve orbits `43_1, 53_1, 67_1, 67_2, 73_1, 73_2, 89_2, 109_1, 109_2, 113_1,
  113_2, 113_3`: `orbLine`, `orbAll`, `coeff_orbForm`, `orbNewform`, `coe_orbNewform`, `orbHecke`;
- at 89: `isWeightTwoHeckeSeq_form89_1`, `gross_formula_89_form89_1`,
  `mul_eq_zero_iff_mem_hyperplane_89_form89_1`, `mem_eisLine_iff_L_89`, and the ten
  `mul_eq_zero_89_form89_1_<D>`;
- `GrossFormulaReal`.

No file of this round contains `sorry`, `axiom` or `native_decide`.

## 10. Commits (branch `lane/gross-simplex-3`)

- `f422c09e`: level 73, `HeckeCoeff`, `HeckeField`, the scripts;
- `8b6dd280`: levels 67 and 89, `Hecke89Odd`;
- `1aba3417`: levels 43, 53 and 113, `coeffEigenOrbit`, the one-pass row check, `orbNewform`;
- `4299f8b0`: level 109;
- the commit adding this report, the doc comment of `GrossFormulaReal` and the integrality
  assertion in `hecke_tables.py`.
