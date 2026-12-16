# T022: Eichler's optimal-embedding theorem, and Gross's Proposition 6.4 for every discriminant

Base branch: `main`. Folder for new files:
`tau-track/TauTrack/Corners/Embeddings/`. Existing files that may change: none.
Size estimate: 3 000–8 000 lines. Written: 16 Dec 2026.

## Goal

At prime level `p`, Gross's formula is in the corpus for every fundamental `D < 0` with `p` inert in `ℚ(√D)`,
but with one named hypothesis per discriminant: Gross's Proposition 6.4 for the Gross point `c_D`
(`GrossPrime.GrossProp64`). It is proved discriminant by discriminant (`Q{p}GrossSmall.lean`,
`Q{p}GrossPrimeD.lean`). The trace formula is in the corpus at 13 levels, also level by level (`Corners/Trace/`,
STRUCTURES 1.334). Both stop at the same classical input: **Eichler's optimal-embedding theorem**.

This task proves Eichler's theorem and uses it to discharge `GrossProp64` for every `D`. The result is the
statement "the amplitude decides the central value" for every inert discriminant at once. It is the rank-zero rung of
the rank ladder (`docs/RANK-LADDER.md`).

## The statement, checked

Let `B` be the quaternion algebra over `ℚ` ramified at `p` and `∞`. Let `O_1, …, O_h` be the right orders of
representatives of the left ideal classes of a maximal order. Let `O_d` be the imaginary quadratic order of
discriminant `d`, with `p ∤ d`. An embedding `φ : O_d → O_i` is *optimal* when `φ(K) ∩ O_i = φ(O_d)`.

- **(E1)** `Σ_i #Emb(O_d, O_i)/|O_i^×| = (1 − (d/p))·h(d)/|O_d^×|`.
- **(E2)** `Σ_i m_i(d) = (1 − (d/p))·h(d)`, where `m_i(d)` is the number of orbits of `O_i^×` acting on
  `Emb(O_d, O_i)` by conjugation. Each orbit has `|O_i^×|/|O_d^×|` elements, so (E1) and (E2) are equivalent.

Here `h(d) = #Pic(O_d)`, and `(d/p)` is the Kronecker symbol. Both are checked exactly by
`scripts/numerics/corners/embeddings/optimal_embeddings.py`:
- 651 pairs `(p, d)`, at the 13 levels of `TernarySplit/`, for `−103 ≤ d ≤ −3`;
- when `p` splits, every `m_i(d)` is zero.

The vector `(#Emb(O_d, O_i))_i` is the vector `e(D)` of the corpus's Gross formulas. For example,
`emb11 (−67) = 6·e_c` and `emb11 (−3) = 2·e_c`, on the hexagonal class `c`.

Classical sources (recalled):
- M. Eichler, *Zur Zahlentheorie der Quaternionen-Algebren*, J. reine angew. Math. 195 (1955).
- M.-F. Vignéras, *Arithmétique des algèbres de quaternions*, LNM 800 (1980), ch. III §5.
- J. Voight, *Quaternion Algebras*, GTM 288 (2021), ch. 30.
- B. Gross, *Heights and the special values of L-series* (1987), §1 and Prop. 6.4.

## Data and theorems already in the corpus

**Gross's formula**
- `GrossPrime/Formula.lean`:
  - `gross_formula`, whose last hypothesis is `GrossProp64 N Θ.L hD_fund (grossPoint Θ.w e)`;
  - `wpair_grossPoint`.
- `GrossPrime/SmallD.lean`: `grossProp64_of_smallDCheck` and `grossProp64_neg_three` / `grossProp64_neg_four`, the
  two corners in general.
- `GrossPrime/PrimeD.lean`: `grossProp64_of_primeDCheck`, the per-discriminant route.
- `GrossZagier/Embeddings.lean`: `root_iff` and `ncard_embSet_eq` (embeddings counted by Gross's ternary form).

**Classes, orders and units**
- `MassFormula/ClassList.lean`: `ClassList`, `card_units`, `row_sum`, `mass`.
- `Corners/Trace/ClassGroup.lean`: `classNo n = #Pic(O_{−n})`, linked to TauCeti's `nat_card_pic`.
- `Corners/Trace/Shapes.lean`: `shapeSide_eq`, the trace formula's shape side.
- `Corners/Trace/CuspTrace.lean`: the trace on the cusp space.
- TauCeti: `TauCeti/NumberTheory/Quaternion/Order/{Basic,Hurwitz,Units}` and `Ramification/`; `hurwitzClassNumber`.

**What is missing**
`docs/CORNERS-TRACE.md` §2 records the search, with octo, a TauCeti grep and a TauTrack grep. Missing:
- optimal embeddings as objects;
- the free action of `Pic(O_d)` on them across the classes;
- the local embedding numbers: `1` at `ℓ ≠ p` for `M₂(ℤ_ℓ)`, and `1 − (d/p)` at `p` for the maximal order of the
  division algebra;
- the saturation of `ℤ[x]` in `O_i`.

## Target statements

1. **Optimal embeddings and saturation.**
   - The optimal order of an element: for `x ∈ O_i \ ℤ`, the order `ℚ(x) ∩ O_i`, its discriminant, and
     `disc ℤ[x] = f²·disc(ℚ(x) ∩ O_i)`.
   - The bijection between elements of trace `s` and norm `m` and pairs (conductor `f`, optimal embedding of
     `O_{(s² − 4m)/f²}`).
   - This is the step `Corners/Trace` needs for the general trace formula.
2. **Eichler's theorem (E1)/(E2)** for the 13 class lists of `TernarySplit/`, at every `d` with `p ∤ d`, not only
   below a bound.
   - The proof is by the classical route: a free and transitive action of `Pic(O_d)` on the pairs (class, embedding
     orbit), with the local counts at `p`.
   - If the general argument is out of reach in this task, prove (E2) at each level for `−300 ≤ d ≤ −3` by a finite
     check against `classNo`, and record exactly which lemma of the general route is missing.
3. **Gross's Proposition 6.4 for every `D`.**
   - Discharge `GrossProp64 N Θ.L hD_fund (grossPoint Θ.w (emb D))` for every fundamental `D` with `N` inert, at the
     levels where the corpus has `ThetaBrandtData`: 11, 17, 19, 67, 73, 89, 109 and 113.
   - Result: `gross_formula_{p}_all`, with no per-`D` hypothesis.
4. **The amplitude rule for every inert `D`.** Generalise `Corners.Twists.Rule.corner_rule` from the two corners to
   every inert fundamental `D`:
   - `Σ_i ψ_i e_i(D) ≠ 0 ↔ L(f, 1)·L(f ⊗ χ_D, 1) ≠ 0`;
   - corollary: with `L(f, 1) ≠ 0`, `L(f ⊗ χ_D, 1) ≠ 0 ↔ Σ_i ψ_i e_i(D) ≠ 0`.
5. **Stretch: the general trace formula.** With items 1 and 2 over an arbitrary `ClassList` at prime level:
   - `tr B(m) = (p − 1)/12·[m = □] + ½ Σ_s H_p(4m − s²)` for every `m` prime to `p`;
   - the trace on the cusp space, `shapes − σ(m)`.

   This replaces the bound `m ≤ 120` of 1.334.

## Rules

- Lean: no `sorry`, `axiom` or `native_decide`. Use `decide +kernel` only for finite checks, split so that no
  declaration is heavy.
- A named hypothesis must be a true classical statement and must not contain the conclusion.
- Search before building: octo, then a grep of TauCeti and TauTrack. Record the queries in the report.
- Every `lake build` runs under a memory cap, one module per call:
  `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 env LEAN_NUM_THREADS=2 LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152 lake build <Module>`.
- Do not change existing files and do not edit `.lake/packages`. Use only the Python in the workshop's virtual
  environment, under a 4 GB cap.

## Report

At the end of this file:
- which items are proved, with theorem names;
- which classical inputs remain, if any, with the searches that found them missing;
- the scripts written and what they assert.
