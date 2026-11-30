# S65 → Hodge: higher-genus rules from the lattice tower

30 Nov 2026. These directions come out of S65's Fourier, prime-power and genus-`n` work
(`docs/S65-TOWER-NOTE.md`, `tau-track/TauTrack/S65/`), and they feed back into the Hodge programme
(S43–S48, S62). The aim is new ground in higher genus by our own method: Plücker points of
Lagrangians, point counts on cones and quadrics, the three climbing moves (free digit, Hensel along a
tangent, one level down), and composition in the Dirichlet algebra. We look for general rules,
uniform in `n`, not case-by-case identities.

Grades:
- **[L]** in Lean;
- **[S]** script-checked;
- **[C]** conjecture or working hypothesis.

Classical results are credited where they are used.

## 0. Principle: one rule per rung, read off the lattice

S65 established the following in genus two:
- **[L]** `S_T = μ ⋆ (μ² χ_Δ id)`.
- **[L]** the climbing identity at every prime.

In degree `n`, by the Veronese map:
- the rank-one rule **[L, file builds, uncommitted]**;
- `S⁽ⁿ⁾_T(p) = p·#Q_T(𝔽_p) − #ℙⁿ⁻¹(𝔽_p)` **[S, n ≤ 4]**.

The working rule for the whole tower:

> **Rule T (tower).** The degree-`n` local factor at `p` is built from point counts of quadrics
> attached to `T`. Each rung composes, in the Dirichlet algebra, the factors of the rung below with:
> - a new `ζ(2s − ·)^{−1}` factor (odd `n`), or
> - a new class-number factor `L(s − n/2, χ_T)` (even `n`).
>
> The character `χ_T` is the Galois action on the middle class of the quadric `Q_T`.

Its classical shadow is Katsurada's (1999) good-prime factors. What is ours is the derivation:
- rank-one matrices and the Veronese map;
- then climbing by the three moves in every degree;
- one argument for all `n` and all `p`, including `p = 2` where the form allows.

## 1. Tate classes of quadrics as the even rungs   [next; L target]

The middle cohomology of a smooth even-dimensional quadric has one extra algebraic class, and
Frobenius acts on it by `χ_T(p) p^{n/2}`.

- **Target A1 [L].** `#Q_T(𝔽_p) = #ℙ^{n−2}(𝔽_p) + [n even]·χ_T(p) p^{(n−2)/2}` for nondegenerate
  diagonal `T`, by Gauss sums (Mathlib `gaussSum_sq`, `quadraticChar_card_sqrts`). Hence:
  - `S⁽ⁿ⁾_T(p) = −1` for odd `n`;
  - `S⁽ⁿ⁾_T(p) = χ_T(p) p^{n/2} − 1` for even `n`.
- **Reading.** The tower's class-number characters are monodromy characters of algebraic classes. A
  pole of `L(s − n/2, χ_T)` at the Tate point happens iff `χ_T` is trivial, iff the middle class is
  defined over `ℚ`. This is Tate's conjecture for quadrics, which is classical and elementary. Here it
  is proved by our counting and placed as the even rungs of the Siegel tower.
- **Target A2 [L].** Climb `p^j` in degree `n` with the same three moves. On the rank-`r` strata of
  `Sym_n(ℤ/p^j)`, Hensel needs the smooth locus of the determinantal variety, and the free-digit and
  one-level-down moves carry over. The expected output is Katsurada's full good factor
  `(1 − X)∏_{i ≤ n/2}(1 − p^{2i}X²)/(1 − χ p^{n/2}X)`, derived uniformly. **New ground:** we know of
  no derivation by these lattice moves in general degree.

## 2. The four curves as a binary form; NS lattices across a genus   [S, then L]

`NS(E × E)` for CM `E` has cross-term part `Hom(E, E)` with intersection form the norm form of
`End(E)`. For `E_i` this is `x² + y²`: the `T = (1, 0, 1)` of the Siegel coefficient (the split key
fact: Hodge lives in the cross terms).

| Siegel side | Hodge side |
|---|---|
| `T` = norm form of `End(E)` | lattice of cross-term Hodge classes |
| `χ_Δ(p)` in `S_T(p)` | Galois action on `Γ_i ↔ Γ_{−i}` (S62 `GaloisTate`) |
| genus of `T` (all the Eisenstein part sees) | isogeny class of `E × E` |
| class of `T` (cusp part) | the surface itself; the ideal class of the CM curve |

- **B1 [S].** Take discriminants with class number `> 1`: `D = −20` (`h = 2`) and `D = −23`
  (`h = 3`). For CM curves `E_a, E_b` with these `D`, compute `NS(E_a × E_b)` and check whether the
  binary forms `Hom(E_a, E_b)` run over the class group (the Deuring–Hecke picture).
- **Rule F (faithfulness) [C].** The Eisenstein coefficient sees the genus; the Hodge lattice sees
  the class. The class information is the cusp-form part on the modular side, matching E₈⊕E₈ vs D₁₆⁺
  on the lattice side.
- **B2 [L].** `Hom(E_a, E_b)` as a rank-2 lattice with the degree form, for the `D = −20` pair.

## 3. Monodromy on NS for every CM order   [L target]

- **Rule M [C → L].** For `E` with CM by an order of discriminant `D`, Frobenius on
  `NS(E × E) ⊗ ℚ_ℓ` has characteristic polynomial `(1 − X)³(1 − χ_D(p) X)` at good `p`. The
  twisted class is the graph of complex multiplication, and `χ_D` is the character of the Siegel
  coefficient at the norm form.
- **C1 [L].** The `ρ` instance: `E_ρ × E_ρ`, `χ₋₃`, norm form `x² + xy + y²`, using the S54 and S56
  pieces (level 27, `η(3z)²η(9z)²`, the hexagonal theta).
- **C2 [L].** The general statement over the S62 `GaloisTate` pattern, parametrised by `D`; pole order
  `3 + [χ_D = 1]`.

## 4. Higher genus: Eⁿ, Hom-Gram matrices and Weil classes   [S, then C]

In `Eⁿ`, the middle-degree cross-term classes come from `Hom`-lattices whose Gram matrices `T` are
`n × n`: the genus-`n` Siegel coefficients.

- **D1 [S].** For `E_i³` and `E_i⁴`, compare the S43 counts of Hodge and Tate classes (the
  `n²(n²−1)/12` and `C(n,2)²` counts of S51 stage 10) with the even/odd rung pattern of Rule T at the
  Gram matrices of the cross terms.
- **Rule W [C].** Even rungs carry exactly the Weil-type classes, the ones defined only over the CM
  field (Weil; Schoen; Markman's classes in S48). These are twisted by `χ_T`. Odd rungs add no
  twisted class. If this holds it puts S48's Weil classes and S65's tower on one footing.
- **D2 [L].** The Frobenius trace on the Weil classes of `X × X̂` (S48 stage 6) as `χ_T(p) p^{n/2}`.

## 5. Where the class first matters: genus 4 and Schottky   [C]

- E₈⊕E₈ and D₁₆⁺ agree up to genus 3 and differ in genus 4 by Schottky's `J` (Igusa 1981). `J`
  vanishes on the Jacobian locus (S44).
- **E1 [C].** The first genus at which the theta tower separates classes coincides with the first
  genus at which the Jacobian/Hodge-locus question is nontrivial: `g = 4` (Engel–de Gaay
  Fortman–Schreieder, unrefereed). We record it as a parallel to test, not a claim.
- **E2 [S].** Numerically isolate the genus-4 cusp part of `Θ_{E₈⊕E₈} − Θ_{D₁₆⁺}` at small `T` and
  compare it with S44's Schottky form.

## Order of work

1. **A1** (Gauss sums, closed form; `GenusVeronese.lean` is in place).
2. **C1** (`ρ` instance of Rule M).
3. **B1** (class number > 1 script).
4. **A2** (climb in degree `n`: the main new-ground target).
5. **D1** (`Eⁿ` comparison).
6. **E2**.

What would be ours, if A2 and Rules T, M and W land:
- a single lattice-move derivation of the Siegel local factors in every degree;
- read as Tate and Weil classes of quadrics and CM abelian varieties;
- with the monodromy characters of the Hodge classes appearing as the class-number characters of the
  Fourier coefficients.
