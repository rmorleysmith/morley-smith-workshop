# S76: braidings from quadratic forms (6 Dec 2026)

The owner chose braidings as the next stage on 6 Dec 2026, after the review of that day
(`docs/REVIEW-2026-12-06.md`, the parity hub). This is S73-PLAN §8.5 stage 4, built as its own
roadmap row. The plan's hypothesis (H2) is that braidings are quadratic forms, with the parity
first.

- Code: `tau-track/TauTrack/Braiding/`, seven files, standard axioms only.
- Outlines: PROOF-OUTLINES "S76".
- Key fact: STRUCTURES 1.84.

## 0. The objects

A *pointed* fusion category has simple objects indexed by a group `A`, with `a ⊗ b = ab`.
TauCeti encodes such a category by its symbols (`CategoryTheory/Monoidal/FSymbols/`):

- **Fusion rules.** `FusionRules.ofMul A`, with `N_{ab}^c = [ab = c]`.
- **F-symbols.** The associator, as one scalar `F^{abc}` for each triple.
  - `FSymbols.ofMul` is the trivial associator, `F = 1`.
  - The pentagon equation, read on these scalars, is the 3-cocycle condition.
- **R-symbols.** The braiding, as one scalar `R^{ab}` for each pair, subject to the two hexagons.

The braided category is the pair (F, R). In this language the Joyal–Street dictionary is a set of
statements about scalars, and Lean can check each one.

## 1. What is proved

| Lean name | Statement | File |
|---|---|---|
| `rSymbolsEquivBichar` | R-symbols over `F = 1` ≃ bicharacters `A × A → Kˣ`; forward hexagon = linear in the 2nd variable, reverse = in the 1st | `Bicharacter` |
| `QuadForm`, `QuadForm.ofBichar` | a quadratic form `q(a⁻¹) = q(a)` with bicharacter polar; `q(a) = β(a, a)`, polar `β(a, b)β(b, a)` | `Quadratic` |
| `QuadForm.map_pow`, `pow_card_eq_one` | `q(aⁿ) = q(a)^{n²}`; `q(a)^{|A|} = 1` when `|A|` is odd | `Quadratic` |
| `QuadForm.ofBichar_halfPolar` | on `|A| = 2m + 1`, `polar^{m+1}` is a bicharacter with diagonal `q` | `Quadratic` |
| `QuadForm.halfPolar_ofBichar` | a symmetric bicharacter on an odd group is `polar^{m+1}` of its diagonal | `Quadratic` |
| `quadForm`, `quadForm_polar_apply` | the self-braiding `a ↦ R^{aa}`; its polar is the double braiding `R^{ab}R^{ba}` | `Classification` |
| `exists_quadForm_eq` | every quadratic form on an odd-order group is a self-braiding over `F = 1` | `Classification` |
| `gaugeEquiv_iff` | odd order: two braidings over `F = 1` are gauge equivalent iff their quadratic forms agree | `Classification` |
| `diagHom`, `diagHom_sq` | a symmetric braiding over `F = 1` has a self-braiding that is a character of order ≤ 2 | `Quadratic` |
| `parity`, `superVec`, `diagHom_parity` | `ℤ/2` with `R^{ab} = (−1)^{ab}`: super vector spaces; symmetric; self-braiding `(−1)^F` | `Parity` |
| `R_ne_of_sq_eq_neg_one` | over `F = 1`, an element of order two never braids with itself by `√−1` | `Parity` |
| `ofCocycle`, `ofAbelianCocycle` | F-symbols from any normalised 3-cocycle; R-symbols from an abelian 3-cocycle `(ω, c)` | `Cocycle` |
| `AbelianCocycle.monodromy_mul_right` | for any associator, the double braiding is a bicharacter | `Cocycle` |
| `AbelianCocycle.sq_self` | `g² = 1` ⇒ `c(g, g)² = ω(g, g, g)`: the twist squared is the associator | `Cocycle` |
| `AbelianCocycle.self_ne_of_coboundary` | a normalised coboundary `ω` forces `c(g, g) ≠ √−1` | `Cocycle` |
| `twoCocycle`, `twoBraiding` | for `ζ⁴ = 1`: `ω = ζ^{2abc}`, `c = ζ^{ab}` on `ℤ/2`, with `R^{gg} = ζ`, `F^{ggg} = ζ²` | `Semion` |
| `semion`, `semion_not_coboundary` | over `ℂ`, `ζ = i`: `F^{ggg} = −1`, `R^{gg} = i`, and its `ω` is not a normalised coboundary | `Semion` |
| `QuadForm.ofQuadraticMap` | a `ℚ/ℤ`-valued quadratic map read through a character `χ` is a `QuadForm` | `Discriminant` |
| `existsUnique_braiding_of_quadraticMap` | odd order: such a form is a self-braiding, unique up to gauge | `Discriminant` |
| `expChar`, `a2QuadForm_gen`, `a2_braiding` | `e(x) = exp(2πix)` on `ℚ/ℤ`; the `A₂` discriminant form has twist `e(1/3)`; its braiding on `ℤ/3` exists and is unique up to gauge | `Discriminant` |

**Gauge equivalence.** `GaugeEquiv Q Q'` means that `R'^{ab} = u(b, a) R^{ab} u(a, b)⁻¹` for a
bicharacter `u`. The identity functor with tensor structure `u` is then a braided monoidal
equivalence, because a bicharacter is a 2-cocycle and so keeps `F = 1`. For the backward direction
of `gaugeEquiv_iff`, put `γ = β′/β`. Then `γ` is alternating, and `u = γ^{−(m+1)}` gives
`u(b, a)/u(a, b) = γ^{2m+2} = γ`.

## 2. The table for `ℤ/2`

The family `ζ` with `ζ⁴ = 1` (`twoBraiding`) gives four braided categories on two simple objects:

| `ζ = R^{gg}` | `F^{ggg} = ζ²` | category | symmetric? |
|---|---|---|---|
| `1` | `1` | `ℤ/2`-graded vector spaces | yes |
| `−1` | `1` | super vector spaces (the parity) | yes |
| `i` | `−1` | the semion | no: double braiding `−1` |
| `−i` | `−1` | the anti-semion | no |

There are two dividing lines, both proved:

- `sq_self` gives `q(g)² = ω(g, g, g)`. So the trivial associator holds exactly the symmetric
  half, `q = ±1` (`R_ne_of_sq_eq_neg_one`).
- `self_ne_of_coboundary` and `semion_not_coboundary` show that no change of gauge moves the
  semion onto `F = 1`. The semion's twist needs a nontrivial class in `H³(ℤ/2, ℂˣ)`.

The parity of S49 is the second row. It is the symmetric braiding whose self-braiding is the
character `(−1)^F` (`diagHom_parity`). By `diagHom_sq`, every symmetric braiding over `F = 1`
carries such a character.

## 3. Odd order: the quadratic form is everything

For `|A|` odd:

- every quadratic form is realised over the trivial associator (`exists_quadForm_eq`), by halving
  the polar form;
- two braidings over `F = 1` with the same form are gauge equivalent (`gaugeEquiv_iff`);
- discriminant forms enter through a character (`existsUnique_braiding_of_quadraticMap`).

**Instance.** The `A₂` lattice has discriminant group `ℤ/3` and generator twist
`e(1/3) = exp(2πi/3)` (`a2QuadForm_gen`). Its braiding is `a2_braiding`. TauCeti supplies the
discriminant form, by its isometry `typeADiscriminantQuadraticIsometry` from the root lattice
`A₂`.

`E₈` is unimodular. Its group is trivial, and TauCeti's
`RSymbols.instUnique` (subsingleton index set) already says that its category is `Vec`.

## 4. Classical results our links reached

No claim of novelty is made. The statements are classical, and the Lean routes are our own.

- **`rSymbolsEquivBichar`.** Over the trivial associator, braidings on `Vec_A` are bicharacters.
  This is the first case of Joyal–Street's classification (*Braided tensor categories*,
  Adv. Math. 102 (1993)). We reach it from TauCeti's Kitaev-convention hexagons by reading each
  hexagon as linearity in one variable.
- **`gaugeEquiv_iff` and `exists_quadForm_eq`.** These are Joyal–Street's theorem
  (braided pointed categories ↔ pre-metric groups `(A, q)`) and Eilenberg–MacLane's
  `H³_ab(A, kˣ) ≅ Quad(A, kˣ)` `[memory]`, restricted to odd order and the trivial associator.
  The route is the half-polar bicharacter `polar^{(n+1)/2}`.
- **`sq_self`.** For an element of order two, `θ_g² = ω(g, g, g)`. This is the classical
  obstruction that puts the semion in the nontrivial class of `H³(ℤ/2, U(1)) = ℤ/2`
  (Moore–Seiberg 1989; Kitaev 2006, Appendix E `[memory]`).
- **`superVec` and `diagHom_sq`.** Super vector spaces and their parity. Deligne's theorem
  classifies symmetric tensor categories as `Rep(G, z)` (*Catégories tensorielles*, 2002
  `[memory]`). Its pointed shadow is `diagHom_sq`: over `F = 1`, a symmetric braiding carries a
  parity character.
- **`a2_braiding`.** The braided category of the `A₂` lattice vertex algebra (level-one `SU(3)`)
  has discriminant form `ℤ/3`, `q = e^{2πi/3}` (Nikulin 1979 for discriminant forms; Dong–Lepowsky
  for lattice VOAs `[memory]`). We reach it from TauCeti's root-lattice discriminant module.

## 5. What the libraries had, and what this adds

The listing was made on 6 Dec 2026 at TauCeti pin `0ebf08ec8a`.

- **TauCeti `CategoryTheory/Monoidal/FSymbols/`** (`Defs, Basic, Model, Extraction,
  Reconstruction, Transport`) has the symbols, the trivial and symmetric `ofMul` symbols, and the
  subsingleton case. Its Transport docstring mentions the `F = −1` symbols of `ℤ/2` with
  `R = ±i` over `ℤ[i]`, but it defines neither them nor any cocycle F-symbols.
- **`Braided/`** (`Adjunction, Balanced, Basic, Functor, ListTensor, Ribbon, TensorPow`) and
  **`Grading/`** (`Adjoint, Character, Classification, MonoidalAut, Universal`) contain no
  bicharacter, quadratic form or abelian cocycle. The grep was for `quadratic`, `bicharacter`,
  `Joyal` and `Eilenberg`. The `Joyal` hits cite their tensor-calculus conventions.
- **Mathlib** has no bicharacters or quadratic forms on groups as braiding data. The octo
  distances were 0.79–0.89.
- **Our corpus** had nothing either. This was found by grep before S76.
- This file set adds:
  - the bicharacter dictionary;
  - cocycle F-symbols and abelian-cocycle R-symbols;
  - the odd-order classification;
  - the parity and the semion as symbols;
  - the obstruction `q² = ω`;
  - the bridge from TauCeti's discriminant forms.

## 6. Open

1. **Even order in general.** Realise every quadratic form on `ℤ/2ⁿ` and on products by an
   abelian cocycle. The `ℤ/2` case is done by `twoBraiding`.
2. **`q` is quadratic for every abelian cocycle.** The polar is already a bicharacter
   (`monodromy_mul_right`). Still to prove is `q(ab) = q(a)q(b)m(a, b)`, where the associator
   terms must cancel.
3. **Gauss sums.** `∑_a R^{aa}` for a discriminant braiding is Milgram's sum. TauCeti's
   `IntegralLattice/Milgram.lean` gives the signature mod 8, so the central charge `c ≡ σ (8)`
   comes from the braiding. This is the next step that reaches S73 (H3) and P2 stage 4.
4. **Modularity.** The double braiding (S-matrix) is non-degenerate exactly when the discriminant
   form is, by TauCeti's `IsNondegenerate`. The `T`-matrix is `q`, and the pair is the Weil
   representation of S73 (H3).
5. **Links inside the corpus.**
   - The half-spin modules of S49 (`(−1)^F`).
   - The lattice vertex algebras of S70: `A₂`, and `E₈` with trivial category.
   - The theta transformation laws at genus `g`, through `Sp(2g, ℤ)` acting on `ℂ[A]^{⊗g}`.
