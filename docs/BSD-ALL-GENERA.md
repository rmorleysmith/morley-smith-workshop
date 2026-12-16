# BSD across the ℚ(ζ₁₂) table: general statements and ways forward

> **4 Dec 2026.** Parts of this file are out of date. `docs/REVIEW-2026-12-04.md` §1 and §3 carry the current
> state of the gains, the walls and the central objects. The text below is unchanged.

30 Nov 2026. Written after the twist batch (S67), to choose the next BSD direction. The all-genera
theorem for Hodge classes (`Zeta12/AllGenera.lean`) is the model: one statement about
`E_i^a × E_ρ^b` in every codimension, read row by row over the four characters `1, χ₋₄, χ₋₃, χ₁₂`
of `ℚ(ζ₁₂)`. This note asks what the matching statements are on the BSD side, what is proved, and
where the next batch should go.

## 1. What the twist batch established

| row | `E_i` (32a) | rank 0 [Lean] | `E_ρ` (27a3) | rank 0 [Lean] |
|---|---|---|---|---|
| `1` | `y² = x³ − x` | `finrank_point_curve32a` | `y² + y = x³` | `finrank_point_curve27a3` (S52) |
| `χ₋₄` | itself (own CM) | same | `y² = x³ − 16` (432) | `finrank_point_curve432` |
| `χ₋₃` | `y² = x³ − 9x` (288) | `finrank_point_curve288` | `y² = x³ − 432` (27a1) | `finrank_point_curveFermat` |
| `χ₁₂` | `y² = x³ − 9x` again | same | `y² = x³ + 432` (432) | `finrank_point_curve432b` |

- The trace rule `a_p(E^d) = χ_d(p)·a_p(E)` holds for every `d` and every short model
  (`frobeniusTrace_shortW_twist`).
- A twist by the curve's own CM character changes no trace, since `a_p = 0` at inert primes
  (`twist_rows_curve32`, `twist_rows_curve27`). So each curve has two isogeny classes of twists.
- The two `E_i` twists are the congruent number curves for `n = 1` and `n = 3`. Their rank 0 is
  Fermat's theorem that 1 is not a congruent number, and the classical fact that 3 is not one.
- Exact numerics (modular symbols, `zeta12_bsd_twists.py`): root number `+1`, `Ш_an = 1` for all
  eight; `L/ω₁ = 1/4, 1, 1/9, 1/3, 1` (32a, 288, 27a3, 27a1, 432).

## 2. One principle, three readings

**The row principle.** If `G = Gal(ℚ(ζ₁₂)/ℚ) ≅ (ℤ/2)²` acts on a ℚ-vector space `V`, then
`V^{Gal(ℚ(ζ₁₂)/K)} = ⊕_{χ ∈ rows(K)} V_χ`, and the `χ`-part of `V` is the trivial part of
`V ⊗ χ`. The rows of `K` are the characters trivial on `Gal(ℚ(ζ₁₂)/K)`: `{1}` for `ℚ`, `{1, χ₋₄}`
for `ℚ(i)`, `{1, χ₋₃}` for `ℚ(√−3)`, `{1, χ₁₂}` for `ℚ(√3)`, all four for `ℚ(ζ₁₂)`.

| reading | `V` | statement | status |
|---|---|---|---|
| Hodge / Tate | Hodge classes of `E_i^a × E_ρ^b` | rank over `K` = `Σ_{rows} c_χ` | **Lean** (`burnside_*`) |
| BSD (points) | `E(ℚ(ζ₁₂)) ⊗ ℚ` | `rank E(K) = Σ_{rows} rank E^χ(ℚ)` | **Lean** (`RankTwistSum.lean`) |
| `L`-functions | `L(M/K, s)` | `= ∏_{rows} L(M ⊗ χ, s)` | Lean for the `H²` packages (S62, S67); classical in general |

For points the principle is Galois descent: `E(L)⁺` (σ-fixed) is `E(K)`, and `E(L)⁻`
(σ-anti-fixed) is `E^L(K)` through TauCeti's `quadraticTwistPointEquiv`. Since
`2P = (P + σP) + (P − σP)`, the two parts fill `E(L)` up to 2-torsion.
`finrank_point_eq_add_finrank_quadraticTwist` proves this for any quadratic `L/K`.
Applied twice, it gives **`rank E_i(K) = rank E_ρ(K) = 0` for every subfield `K` of `ℚ(ζ₁₂)`**
(`finrank_point_curve32a_QSqrtNegOne`, …, `finrank_point_curve27a3_QZeta12`). That is the rank
side of BSD for the whole table, in Lean.

## 3. The full decomposition of `H^n(E_i^a × E_ρ^b)`

`AllGenera` keeps only the classes `e_R f_S` with `|R| = |S|`. Keeping all of them
(`Zeta12/OddRows.lean`, Lean):

- `H^n(E^a)` has basis `e_R ∧ f_S`, `|R| + |S| = n`, of size `C(2a, n)` (`card_cohIdx`).
- The block `|R| = r, |S| = s` has character `ψ^r ψ̄^s = N^s ψ^{r−s}`. With its swap it carries
  the CM newform `f_{ψ^j}`, `j = r − s`, of weight `j + 1`, with multiplicity `C(a,r)·C(a,s)`.
- `dim_split`: `C(2a, n) = [n even]·C(a, n/2)² + 2·Σ_{s<r} C(a,r)·C(a,s)`. These are the Hodge
  block plus the CM forms.
- `swap_fixed_eq_empty_of_odd`: in odd degree an inert Frobenius fixes no basis class. Odd
  cohomology is made entirely of CM forms, never of Hodge rows.
- On `E_i^a × E_ρ^b`, the `E_ρ`-diagonal part (`|U| = |V|`) carries the Hodge rows `1, χ₋₃` of
  `E_ρ`. So `f_{ψ_i^j}` appears twisted by both, with multiplicity
  `C(a,r)C(a,s)·T±(C(b,u))`, the same `T±` as in `AllGenera`. Symmetrically, `f_{ψ_ρ^l}` appears
  twisted by `1, χ₋₄`. **The twists of the table are forced by the products.**
- When both `|R| ≠ |S|` and `|U| ≠ |V|`, the piece is the 4-dimensional induction of
  `ψ_i^j ψ_ρ^l` from `ℚ(ζ₁₂)`: the Rankin–Selberg product `f_{ψ_i^j} ⊗ f_{ψ_ρ^l}`.

So `L(H^n(E_i^a × E_ρ^b), s)` is a product of three kinds of factor:
- Dirichlet `L`-functions (the Hodge rows, `n` even; poles = Tate);
- twisted CM newforms `f_{ψ^j} ⊗ χ`;
- Rankin–Selberg products.

For `n` odd the centre of `H^n` is the centre of every factor.

## 4. The BSD / Beilinson–Bloch table

**Conjecture (Beilinson–Bloch; BSD when `n = 1`).** For `n = 2c − 1`:

`rank CH^c(A/K)_hom = ord_{s=c} L(H^{2c−1}(A)/K, s)`.

By §3 the right side is `Σ (multiplicity) · ord_centre L(f_{ψ^j} ⊗ χ)` plus the Rankin–Selberg
terms.

Central orders of `f_{ψ^j} ⊗ χ` (weight `j + 1`, trivial character), exact. Root numbers come
from Atkin–Lehner eigenvalues. Vanishing comes from the central monomial of the modular symbol
`{0, ∞}`, by linear algebra over ℚ (`scripts/numerics/zeta12_psi_central.py`). In every case
`w = −1` iff the central coefficient is 0.

| `j` | `E_i`: rows `1, χ₋₄, χ₋₃, χ₁₂` (levels) | `E_ρ`: rows `1, χ₋₄, χ₋₃, χ₁₂` (levels) |
|---|---|---|
| 1 | `+ + + +` (32, 32, 288, 288) | `+ + + +` (27, 432, 27, 432) |
| 3 | `+ + + +` (32, 32, 288, 288) | `+ − + −` (9, 144, 9, 144) |
| 5 | `− − − −` (32, 32, 288, 288) | `− − − −` (27, 432, 27, 432) |
| 7 | `− − − −` | `+ + + +` (27, 432, 27, 432) |
| 9 | `+ + + +` | `− + − +` (9, 144, 9, 144) |
| 11 | `+ + + +` | `− − − −` (27, 432, 27, 432) |

Levels stay 32/288 for `E_i` and 27/432 (9/144 when `3 | j`) for `E_ρ`. The central symbol
coefficients for `w = +1` are non-zero integers, for example `384` (`E_i`, `j = 3`) and `18`
(`E_ρ`, `j = 3`).

**Root-number law (observed for odd `j ≤ 17`).**
- `E_i`: `w(f_{ψ_i^j} ⊗ χ) = +1` iff `j ≡ 1, 3 (mod 8)`, the same on all four rows.
- `E_ρ`, rows `1, χ₋₃`: `+1` iff `j ≡ 1, 3, 7 (mod 12)`.
- `E_ρ`, rows `χ₋₄, χ₁₂`: `+1` iff `j ≡ 1, 7, 9 (mod 12)`. The two halves differ exactly when
  `3 | j`.
- Predicted before computing and then confirmed at `j = 13, 15, 17` (seven cases).
- Periodicity of this kind is what the local root numbers at 2 and 3 of a power of a Hecke
  character give, so this is the expected shape. The period and the rows are what the table adds.

Readings:
- `j = 1` is the twist batch: BSD rank 0 everywhere.
- **`j = 3`, `E_ρ`, rows `χ₋₄, χ₁₂`: the first forced zero.** `L(ψ_ρ³ ⊗ χ₋₄, 2) = 0` (weight 4,
  level 144, `w = −1`). Beilinson–Bloch predicts a null-homologous codimension-2 cycle of infinite
  order on `E_ρ³` over `ℚ(i)`, in the `ψ_ρ³ ⊗ χ₋₄` part of `H³`. Equivalently, on the cube of
  the twist `y² = x³ − 16` over ℚ.
  - The Gross–Schoen modified diagonal is torsion on `E³` for `(E, O)` (Gross–Schoen 1995), so
    the cycle has to use the CM.
  - Schoen's complex multiplication cycles (built from graphs of CM endomorphisms on Kuga fibre
    varieties) are the classical construction of this kind ([Schoen, TAMS 339 (1993)]). So are
    our own S47/S48 explicit cycles.
  - *Update (15 Dec 2026, experiment E2; `RANK-AND-GENUS.md` §6).* "Has to use the CM" holds on `E′³`. There
    `S₃` acts with the Koszul sign, and the `ψ³χ₋₄` piece sits outside `Λ³H¹`, so no symmetric cycle reaches it. On
    `X₀(432)³` it does not hold. `E_ρ` occurs there 5 times as an oldform, and `Λ³H¹(X₀(432))` holds 10 copies of the
    piece through `Λ²` of that multiplicity space. Hence a Gross–Kudla–Schoen cycle pushed to `E_ρ × E_ρ × E′` by
    two different degeneracy maps is a candidate that uses no CM endomorphism (prediction). The `χ₋₄` and `χ₁₂` rows
    give the same newform of level 144.
- **`j = 5`: every row of both curves vanishes.** That predicts codimension-3 cycles on
  `E_i⁵` and `E_ρ⁵` over ℚ. Beyond that, `E_i` vanishes again at `j = 7, 13, 15` and `E_ρ`
  at `j = 9, 11, 17` (rows `1, χ₋₃`).
- The vanishing for odd powers of a Hecke character, by sign, and the square-root formulas for
  the non-vanishing ones are classical: Rodriguez Villegas–Zagier, Rodriguez Villegas–Yang. The
  link here is that the table's rows say which twist each power lands on.

## 5. Families beyond the table

The table is the quadratic slice of two classical families:
- `E_i`: quartic twists `y² = x³ − Dx`. The congruent number curves are `D = n²`, and the
  table's `E_i` twists are `n = 1, 3`. **Tunnell's theorem** turns BSD for this family into
  counts of lattice points of ternary forms (`2x² + y² + 8z²` against `2x² + y² + 32z²`), through
  Waldspurger and the weight-3/2 Shimura lift.
- `E_ρ`: sextic twists `y² = x³ + k`, the Mordell curves. The cube-sum curves
  `x³ + y³ = n ↔ y² = x³ − 432n²` contain the Fermat cubic 27a1 at `n = 1`. Rodriguez
  Villegas–Zagier give the theta-type formula for their central values.
- Our ℚ(∛2) descent covers exactly `y² = x³ + 2c³`, the quadratic twists of `y² = x³ + 2`
  (rank 1). All four `E_ρ` rows are `c = ±2, ±6`.

## 6. Ways forward

**A. The row principle for points: done** (`RankTwistSum.lean`, 30 Nov 2026). Rank 0 of `E_i`
and `E_ρ` over every subfield of `ℚ(ζ₁₂)`. The general theorem works for any quadratic extension
and any Weierstrass curve, so it serves any later twist family.

**B. The full BSD formula for all eight twists.**
- Reuse the S56 pipeline that gave BSD for 27a3 from `Ш` finite with `Ш[p] = 0` for `p ≥ 5`:
  central value via the CM lattice, period, Tamagawa, torsion, `Ш[2] = 0` and `Ш[3] = 0`.
- The 2-descents just done give `Ш[2]` only after a local (Selmer) version of the mod-8 argument.
- Cost: large (S56 took a day for one curve), but mostly mechanical. Value: consolidation, not
  new structure.

**C. Beilinson–Bloch in all genera: §3–§4 as a programme.**
- C1. Extend the central-order table (more `j`; the Rankin–Selberg terms `ψ_i^j ψ_ρ^l`) and
  prove the multiplicity formula on `E_i^a × E_ρ^b` in Lean (the `T±`-weighted extension of
  `dim_split`).
- C2. Find the cycle the first zero predicts: on `E_ρ³` over `ℚ(i)`, the `ψ³ ⊗ χ₋₄` part of
  `H³`. Construct candidates from graphs of `[ρ]`, `[i]`-twists and the S47 cycles. Test
  null-homology in Lean (cohomology class 0, as in the Hodge files) and non-triviality
  numerically (Abel–Jacobi).
- Cost: research-level for C2. Value: this is the direct BSD analogue of the all-genera
  theorem, and it joins Hodge (cycles) and BSD (central values) in one object.

**D. The families: Tunnell and Rodriguez Villegas–Zagier.**
- The BSD statements for all twists at once are lattice-point counts of ternary forms. That is
  the S56 lattice-point path and the open weight-3/2 item of S57.
- Lean targets: the ternary theta series as modular forms, and Tunnell's counts for given `n`.
  Status (4 Dec 2026): the transformation laws of Tunnell's four forms (the two ternary theta series and
  `η(8z)η(16z)θ(2z)`, `η(8z)η(16z)θ(4z)`) are in Lean (`Siegel/HalfIntegralLaw.lean`, STRUCTURES 1.43).
  Status (5 Dec 2026): the series identity and the counts are in Lean (`Siegel/TunnellSeries.lean`): the
  `n`-th coefficient of `η(8z)η(16z)θ(2mz)`, `n` odd, vanishes exactly when
  `#{x² + 2my² + 8z² = n} = 2·#{x² + 2my² + 32z² = n}`. The cusp conditions are in Lean
  (`Siegel/TunnellCusps.lean`): the two forms `η(8z)η(16z)θ(2mz)` vanish at every cusp, by their squares as eta
  quotients. Not yet: Waldspurger's link from these coefficients to `L(Eₙ, 1)`.
  The theorem `n` congruent ⇒ counts equal (Coates–Wiles direction) is far.
- Value: the classical "all `n`" BSD statement, in our own lattice language.

**Chosen (1 Dec 2026): C.** Work in `docs/S68-BEILINSON-BLOCH.md`: the root-number law proved from Tate's rule, the mixed pieces, Schoen's family.

**Recommendation.**
- A is done.
- Next, **C1 with C2 as its target**, because it is the generalisation the all-genera theorem
  asks for. Its first prediction (`E_ρ³`, row `χ₋₄`) is concrete and small.
- Keep D as the alternative if we would rather stay with curves and lattice points.
- B is consolidation and can wait.

## References

- C. Schoen, *Complex multiplication cycles on elliptic modular threefolds*, Duke Math. J. 53
  (1986); *Complex multiplication cycles and a conjecture of Beĭlinson and Bloch*, Trans. AMS 339
  (1993), 87–115.
- F. Rodriguez Villegas, D. Zagier, *Square roots of central values of Hecke L-series* (1993);
  *Which primes are sums of two cubes?* (1995).
- F. Rodriguez Villegas, T. Yang, *Central values of Hecke L-functions of CM number fields*, Duke
  Math. J. 98 (1999).
- J. Tunnell, *A classical Diophantine problem and modular forms of weight 3/2*, Invent. Math. 72
  (1983).
- B. Gross, C. Schoen, *The modified diagonal cycle on the triple product of a pointed curve*,
  Ann. Inst. Fourier 45 (1995): the modified diagonal is torsion for a hyperelliptic curve with
  a Weierstrass base point, which includes `(E, O)`.
- J. Silverman, *The Arithmetic of Elliptic Curves*, X.1 (complete 2-descent).
