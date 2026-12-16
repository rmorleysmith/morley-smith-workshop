# Volumes: masses, class numbers, Tamagawa numbers and the BSD constants as one package

Written 16 Dec 2026. Proposed structure: STRUCTURES 1.314. Status: a plan, with one new numerical check.

## Purpose

Several invariants in the corpus are the same kind of object: a volume of an adelic quotient, or the constant term of
an Eisenstein series. These are masses of genera, class numbers, the Tamagawa numbers of groups, the Tamagawa numbers
`c_p` in the BSD formula, Petersson norms and modular degrees. This note collects the classical identities between
them, what the corpus has of each, and how far the package can stand in for the theory of automorphic representations
in two goals:

- **G1.** Strong BSD at prime level as one rule (task T018).
- **G2.** Modularity beyond per-curve certificates. Wiles's route needs residual modularity (Langlands–Tunnell) and
  modularity lifting.

## 1. The identities

1. **The mass is a constant term.** `Σ_j 1/#O_j^× = (p − 1)/24` for the maximal orders of the quaternion algebra
   ramified at `p` and `∞`. The genus average `Σ_j θ_{L_ij}/(2w_j)` of the quaternary theta series agrees with the
   level-`p` Eisenstein series in every coefficient of index ≥ 1; the constant terms then agree too, because a nonzero
   constant is not a modular form of weight 2. This is Eichler's argument, and Siegel–Weil in this case.
   *Corpus:*
   - the row sums of every Brandt matrix, proved against the Eisenstein series at 14 levels (1.310, 1.312);
   - `EvenQuatGram.thetaForm`, a weight-2 modular form on `Γ₀(N)` for every even quaternary lattice of determinant
     `N²`.
   - The uniform proof is in progress (branch `deep/mass-formula`).
2. **Siegel–Weil and Tamagawa numbers.** The mass of a genus is a Tamagawa number times a product of local densities.
   `τ(SL₁(B)) = 1` gives Eichler's formula, and `τ(SO(n)) = 2` gives the Smith–Minkowski–Siegel formula (Weil).
   *Corpus:* `Siegel/Volume.lean`, the volume of the Siegel domain; it notes that the mass formula and
   `τ(Sp₂ₙ) = 1` are not formalised. TauCeti has `vol(O(n))`.
3. **Class numbers are Eisenstein coefficients.** The Hurwitz class numbers `H(n)` are the coefficients of Zagier's
   Eisenstein series of weight 3/2. Gauss's `r₃(n) = 12H(4n) − 24H(n)` is Siegel–Weil for the genus of `x² + y² + z²`,
   which has one class. *Corpus:*
   - Hurwitz class numbers in Tunnell's classes (`GrossZagier/TunnellClassesHurwitz*`);
   - the traces of Brandt matrices and `τ` from one class-number vector (1.308, numerical).
   - Modularity in weight 3/2 is open (S57).
4. **BSD is a Tamagawa-number statement** (Bloch, 1980; Bloch–Kato in general). The BSD constant of `E` is the
   Tamagawa number of an extension of `E` by `G_m`, and the `c_p` are its local volume factors. *Corpus:* Bloch is
   cited in `S51/GeneralisedBSD.lean` and `S73/GroupExt.lean`. The Tamagawa numbers `c_p` come from Tate's algorithm
   (TauCeti).
5. **The Brandt self-pairing** (checked numerically, 1.314). For a prime `N`, an optimal curve `E` of conductor `N`,
   its primitive Brandt eigenvector `ψ` and the weights `w_j = #O_j^×/2`:

   `Σ_j w_j ψ_j² = deg(φ_E)·c_N(E)`.

   This holds at all 14 curves of the generated levels 11 to 197
   (`scripts/numerics/brandt_degree/brandt_degree_check.py`). With Zagier's `deg φ_E = 4π²‖f‖²/vol(E)` and
   Rankin–Selberg (`‖f‖²` is a multiple of `L(Sym² f, 1)`), it gives one chain:

   the supersingular weights → the modular degree times a BSD Tamagawa number → the Petersson norm → the adjoint
   `L`-value.

   The adjoint `L`-value also measures the congruences of `f` with other forms (Ribet, Zagier). That is the invariant
   `η` of Wiles's numerical criterion.

   *Source.* The identity is Mestre's ("La méthode des graphes", Katata 1986, Theorem 3.3(5), stated there without
   proof), in the form `n·δ = Σ ω_E λ_E²`. Here `n` is the modular degree of the optimal curve, `λ` is the primitive
   eigenvector, and `δ = ord_N(Δ_min)`. Mestre and Oesterlé (Crelle 400, 1989, §5) prove `δ = #E(ℚ)_tors` for an
   optimal curve of prime conductor. Emerton ("Optimal quotients", Math. Ann. 2003, Theorem B) generalises this:
   the torsion maps isomorphically onto the component group, so `c_N = #E(ℚ)_tors`. Kazalicki–Kohen state the identity
   as `⟨v_E, v_E⟩ = t·D_E`, with `D_E` the congruence number; `D_E = deg φ_E` at prime level. So the identity reads
   equally `Σ_j w_j ψ_j² = deg(φ_E)·#E(ℚ)_tors`.

   In the BSD formula `c_N` sits in the numerator and `#E(ℚ)_tors²` in the denominator. At prime level they partly
   cancel, so `L(E, 1)/Ω = #Ш/#E(ℚ)_tors`; for example, `L(11a1, 1)/Ω = 1/5`.

## 2. What the goals need, and where the package can stand in

**G1 does not need Langlands–Tunnell.** Each curve's modularity is a certificate: the modular parametrisation,
checked to Sturm's bound, plus Honda's formal groups. The package can supply per-curve inputs from the quaternion side,
uniformly in `p`:
- completeness of the class lists, from identity 1;
- `c_N` and `deg φ_E`, from identity 5;
- `L(E, 1)/Ω`, from Gross's formula `L(E, 1)·L(E^D, 1) ∝ ⟨φ_E, e_D⟩²/⟨φ_E, φ_E⟩`. The corpus has it at 11 and 37, and
  its two uniform inputs at every level: `RankinSelbergOne` and `GrossTraceAllD`. Only Gross's height-pairing step
  (Proposition 6.4, `GrossHeightPrime`) is written per level.

**G2 needs two things.**
- **Modularity lifting.** In Wiles's numerical-criterion form, lifting compares two invariants: the order of the
  Selmer group of `Ad⁰ρ`, and the congruence module `η`, which is governed by `L(Ad f, 1)` over a period. That is the
  shape of a Tamagawa-number statement for the adjoint (Diamond–Flach–Guo). Identity 5 computes the modular-degree side
  of `η` from the Brandt module.
- **Residual modularity.**
  - *What Langlands–Tunnell uses.* Cyclic cubic base change through the trace formula. The Gelbart–Jacquet lift is
    already needed in the tetrahedral case, to pin down the descent. The octahedral case adds quadratic base change and
    the non-normal cubic base change of Jacquet–Piatetski-Shapiro–Shalika.
  - *Where the theta correspondence stops (literature check, 16 Dec 2026).* A positive-definite theta series in `r`
    variables has weight `r/2`, so weight one means binary forms, which give only dihedral forms. The Jacquet–Langlands
    correspondence from quaternion algebras over `ℚ` reaches weight ≥ 2 only. Shimura–Waldspurger pairs weight `k + ½`
    with weight `2k`, so it never lands in weight one. The inclusion `S₄ ⊂ SO(3)` concerns `Ad ρ` on `GL₃`, which is the
    Gelbart–Jacquet side; Shimura's metaplectic theta integral enters there, together with the converse theorem for
    `GL₃`. No published route proves the tetrahedral or octahedral case through Siegel–Weil or ternary lifts.
  - *The quaternion reformulation.* Serre's letter to Tate (7 Aug 1987; Israel J. Math. 95, 1996): mod-`p` Hecke
    eigensystems of every weight are those of `𝔽̄_p`-valued functions on the quaternion algebra ramified at `{p, ∞}`.
    So residual modularity of `ρ̄_{E,3}` is equivalent to a mod-3 Brandt eigenvector, with eigenvalues `a_ℓ(E) mod 3`,
    for Eichler orders of level `N` in the algebra ramified at `{3, ∞}`. That is our language, but it restates the
    problem; it does not supply the eigenvector.
  - *Formalised elsewhere.* `anthropics/fermats-last-theorem` (Lean 4.33.1, Mathlib `v4.33.0`; September 2026; checked
    with comparator and the independent kernel nanoda) proves the octahedral case Wiles needs. The theorem is
    `LanglandsTunnell.exists_isWeightOneChiNegThreeRealized_eq_trace_lift`. It also proves the modularity of every
    semistable integral Weierstrass model in the sense that the `a_ℓ` match at good primes
    (`WeierstrassCurve.modularity_of_semistableModel`). Every curve of prime conductor is semistable. The Imperial
    College FLT project avoids Langlands–Tunnell: it uses potential modularity from a dihedral (theta-series) start, via
    Moret-Bailly.

## 3. Tests, in order

- **V1.** Eichler's mass formula, uniform in `p`, and completeness at the generated levels. **Done at thirteen levels**
  (STRUCTURES 1.316): unconditional there, and uniform in `p` given the local over-module counts.
- **V2.** Gross's formula at every prime level, from the generated quaternion data plus a general height-pairing
  step. It would replace the per-curve period bridges for `L(E, 1)/Ω` in G1.
  **Done at eight levels** (STRUCTURES 1.315), with Prop. 6.4 checked below Sturm's bound.
- **V3.** Identity 5 numerically at every prime `N < 700`. Then decide what a Lean statement can carry: `c_N` is in
  Lean through Tate's algorithm, and `deg φ_E` needs the parametrisation.
- **V4.** Gauss's three-squares theorem as Siegel–Weil, as the first case of identity 3 in Lean.
- **V5.** Settled by the literature check (§2): theta lifts over `ℚ` do not reach weight one beyond the dihedral
  case. The live questions are now:
  - the mod-3 Brandt reformulation (Serre's letter), and whether it gives anything for families of curves;
  - connecting our prime-level curves to the external semistable modularity theorem. That theorem gives `a_ℓ`
    matching at good primes for a form on some `Γ₀(M)`. From there, newform theory, the level `N` and our Brandt
    eigenline remain.

## 4. Octonions, `G₂` and rank 16 (added 16 Dec 2026)

**The octonion algebras over `ℚ`.** An octonion algebra is classified by its norm form, a 3-fold Pfister form. Every
such form is hyperbolic over `ℚ_p`: an 8-dimensional form is isotropic there, and an isotropic Pfister form is
hyperbolic. By Hasse–Minkowski there are therefore exactly two octonion algebras over `ℚ`, the definite one and the
split one (Springer–Veldkamp). So, unlike the quaternions, there is no family ramified at `p`, and no octonion Brandt
module indexed by primes.
- **Coxeter's integral octonions** (Coxeter 1946; Dickson) are a maximal order with 240 units. Its norm form is the
  `E₈` lattice, so its theta series is `E₄`, and its class number is one.
- **The prime-by-prime arithmetic moves to the automorphism group `G₂`.**
  - Gross ("Groups over ℤ", Invent. Math. 1996) makes `G₂` a group over `ℤ` through Coxeter's order, and his
    algebraic modular forms ("Algebraic modular forms", Israel J. Math. 1999) on the compact form with level are the
    successor of the Brandt module. Lansky and Pollack computed Hecke operators there.
  - On split `G₂`, Pollack's quaternionic modular forms have Fourier coefficients indexed by binary cubic forms, so by
    cubic rings (Gan–Gross–Savin, Duke 2002).
  - The relation of `G₂` forms to Siegel forms of genus 2, named in the side discussion, is to be checked before use.
- **Corpus.** `E₈` and its theta series, for example `thetaE8E8_eq` and `e8Char_eq_theta` (`Braiding/`) and
  `S55/EisensteinTable`. Octonions as an algebra are not formalised here; only `S73/ZetaBridge.lean` mentions them.

**Rank 16.** The even unimodular lattices of rank 16 form one genus of two classes, `E₈ ⊕ E₈` and `D₁₆⁺`. Their theta
series are equal, `E₄² = E₈` (Milnor's isospectral tori). The corpus has this as `E₄_sq_eq_d16` (`Braiding/WorkedGluing`).
- **The mass (checked exactly, `scripts/numerics/volumes/rank16_mass_check.py`).** The Minkowski–Siegel mass of rank
  16 is `691/277667181515243520000 = 1/|Aut(E₈ ⊕ E₈)| + 1/|Aut(D₁₆⁺)|`, with `|Aut(E₈ ⊕ E₈)| = 2·|W(E₈)|²` and
  `|Aut(D₁₆⁺)| = 2¹⁵·16!`. In rank 8 the mass is `1/|W(E₈)|`. The numerator 691 comes from `B₁₂ = −691/2730`, that is
  from `ζ(−11)`. The same prime gives Ramanujan's congruence `τ(n) ≡ σ₁₁(n) (mod 691)` (classical).
- **The quaternion proof does not carry over directly.** At level 1 every theta series has constant term 1 and
  `M₈(SL₂(ℤ))` is one-dimensional, so comparing theta series with the Eisenstein series says nothing about the mass.
  The quaternion proof works because the representation numbers of `I_i⁻¹I_j` count ideals of norm `m` from a fixed
  class, which is a local count (Eichler's commutation). Here the analogue of the Brandt matrices is Kneser's
  `p`-neighbours, the Hecke operators of the orthogonal genus. Their row sums are local counts, and their detailed
  balance gives the ratio `|Aut(D₁₆⁺)| : |Aut(E₈ ⊕ E₈)|`, but not the total. The total is Siegel's computation with
  local densities, with `τ(SO) = 2`.
- **The difference of the two theta series** vanishes in genus 1, 2 and 3, and in genus 4 it is the Schottky form
  (Igusa; the corpus has `schottkyVanishes_E8_D16_one` and the S44 Schottky files). Chenevier–Lannes (*Automorphic
  forms and even unimodular lattices*, 2019) treat Kneser neighbours in ranks 8, 16 and 24 through automorphic forms.

**Tests.** Rank 24 stays out, as decided earlier.
- **V6.** The rank-16 mass: exact numerics are done. In Lean, the first piece is the 2-neighbour relation between
  `E₈ ⊕ E₈` and `D₁₆⁺`: detailed balance, as in a Brandt system, and the ratio of the automorphism groups. Siegel's
  local densities give the total.
- **V7.** Coxeter's integral octonions as a ring in Lean: the 240 units, the norm form equal to `E₈`, and the theta
  series equal to `E₄`, against the corpus's `E₈` work. First check with octo whether Mathlib has octonions or a
  Cayley–Dickson construction.
- **V8, later.** Gross's algebraic modular forms on `G₂` at small prime levels: the octonion successor of the Brandt
  module, compared with the class numbers tabulated in the literature.

## 5. The derivative: rank one (added 16 Dec 2026)

Kudla's programme reads the Gross–Zagier formula as the *derivative* of a Siegel–Weil Eisenstein series, an
incoherent one, at its centre: the arithmetic Siegel–Weil formula. The Fourier coefficients of the derivative are
heights of Heegner (special) cycles, that is, arithmetic intersection numbers (Kudla, Annals 1997; Kudla–Rapoport–Yang,
*Modular forms and special cycles on Shimura curves*, 2006). The local intersection numbers at supersingular points
are again counts on quaternion orders (Gross–Keating). So the package's principle, "a volume is a constant term",
has a derivative form: "a height is the derivative of a constant term".

- **V9.** Before the analytic half of Gross–Zagier goes to Gemini (T001, holomorphic projection; T002, the
  Rankin–Selberg derivative), compare that route with the derivative of the level-`N` Siegel–Weil Eisenstein series.
  The comparison should use the corpus's genus-2 Siegel Eisenstein work (S65), the Brandt module (1.312) and the
  Gross–Keating counts, and decide which route reuses more of the corpus.
  **Result (16 Dec 2026, `docs/V9-REPORT.md`): the classical route.** The Rankin–Selberg identity on `Re s > 0` is
  already proved inside `petersson_trace_eq_central_L_product` (a local step, `heq_U`), so T002 starts by exporting
  it. Heights are to be taken on `E`, not on `J₀(N)`: TauCeti has `canonicalHeight` on elliptic curves but no
  Jacobians of curves and no Hecke correspondences. The first instances are `N = 11`, `D = −7`, `m = 3`, which is
  purely archimedean, and then 37a1 over `ℚ(√−7)` at `m ∈ {3, 5}`. The three largest pieces are:
  - the archimedean identity, comparing Gross–Zagier's Green function with Néron's function on `E(ℂ)`;
  - holomorphic projection (T001) and the coefficient formula;
  - Néron local heights on `E`.
  Kudla's route needs all of the above and more, so it is kept as a pattern only. Gross's formula (1.315) covers the
  definite case and special values, not derivatives, so it serves as a template and a cross-check.

## 6. Buildings and torsion (added 16 Dec 2026)

**The Brandt module is a quotient of a building.** For a prime `ℓ ≠ p`, the vertices of the Bruhat–Tits tree of
`PGL₂(ℚ_ℓ)` are the maximal orders of `B ⊗ ℚ_ℓ`.
- The `S`-arithmetic group `Γ` of norm-one units of `O[1/ℓ]` acts on the tree with finitely many orbits. The vertex
  stabilisers are the unit groups `O_i^×`, and the Brandt matrix `B(ℓ)` is the adjacency operator of the quotient
  graph. This graph is the supersingular `ℓ`-isogeny graph, a Ramanujan graph (Pizer 1990; Lubotzky–Phillips–Sarnak).
- Kneser's `p`-neighbours in §4 are the same picture for the building of `SO(n)(ℚ_p)`. Gross's algebraic modular
  forms on `G₂` (§4) live on the building of `G₂(ℚ_p)`.
- **What the picture gives.**
  - *The mass is a volume.* Serre's formula for groups acting on trees (*Trees*, 1980; with "Cohomologie des
    groupes discrets", 1971, and Harder's Gauss–Bonnet theorem, 1971) gives the orbifold Euler characteristic
    `χ(Γ) = Σ_v 1/#Γ_v − Σ_e 1/#Γ_e`. The quotient has `2h` vertices, `h` of each type, and every vertex has `ℓ + 1`
    edges, so `χ(Γ) = (1 − ℓ)·Σ_i 1/#O_i^×`. This count is ours and is to be checked against Serre. The mass is
    `Σ_i 1/#O_i^× = −ζ(−1)(p − 1)/2` (Eichler), so `χ(Γ)` is a value of `ζ` at −1, as Harder's theorem predicts.
  - *Connectivity is strong approximation:* every class is reached from `O₀` by `ℓ`-neighbours. That is how the
    generator enumerates classes, but proving that every class is reached needs strong approximation.
  - *The spectral gap is the Hasse bound* `|a_ℓ| ≤ 2√ℓ` on the cuspidal part. It drives the equidistribution of
    Gross points (Duke's theorem and its quaternion analogues), which is how one finds many `D` with
    `⟨φ_E, c_D⟩ ≠ 0`.

**Torsion from the same lattice (checked at 13 levels).** Let `X` be the degree-0 sublattice of `ℤ^h` with
`⟨e_i, e_j⟩ = w_i δ_ij`. It is the character group of the toric part of the special fibre of `J₀(p)` at `p`, with
Grothendieck's monodromy pairing (SGA 7; Deligne–Rapoport; Ribet 1990). Its discriminant group is the component group
`Φ_p(J₀(p))`, whose order Mazur (1977) found to be the numerator of `(p − 1)/12`; Ogg's cuspidal group and the
rational torsion of `J₀(p)` have the same order. With `disc(X) = (∏_i w_i)·Σ_i 1/w_i`, the check at all 13 generated
levels (`scripts/numerics/volumes/component_group_check.py`) confirms `disc(X) = num((p − 1)/12)`, which is the mass
formula again. Two examples: 89 gives 22 and 197 gives 49.

Mestre's identity (§1, item 5) is the `E`-isotypic part of the same statement: the pairing restricted to the line
`ℤψ_E` has `⟨ψ_E, ψ_E⟩ = deg φ_E·#E(ℚ)_tors`. So the torsion of a lattice built from the supersingular weights gives
`#E(ℚ)_tors` and the component group, two of the BSD numbers.

**Wider context, not ours to claim.**
- Cheeger–Müller: Reidemeister torsion equals analytic torsion.
- Bergeron–Venkatesh (2013): torsion homology of arithmetic groups grows like volume.
- Calegari–Venkatesh: a torsion Jacquet–Langlands correspondence. Torsion classes in the homology of arithmetic
  groups match between a group and its quaternion form, as the characteristic-0 forms do through Eichler's basis
  problem.

**Tests.**
- **V10.** In Lean, at the generated levels: the discriminant of `X` equals `num((p − 1)/12)`. This is immediate from
  `mass_units{p}` and the weights. The identification with the component group needs the geometry of the special
  fibre, and is not attempted.
- **V11 (sources read 16 Dec 2026).** "Arithmetic tensor geometry" is the term of OpenAI's preprints in `openai/math`:
  family 382 (*Arithmetic tensor geometry*, 11 Dec 2026, with periods and transcendence) and family 385 (*Simultaneous
  adelic comparison and arithmetic tensor geometry*, 14 Dec 2026, behind the Beal paper). The abc/Vojta family (383)
  and the ERH family (384) were released on 11 Dec. Read so far: the contents entries, the Lean guides, and the
  introductions of the papers on arithmetic tensor geometry, simultaneous adelic comparison and ERH.
  - **Definitions.** A placed tensor has each index at a point of the plane. A tensor functional
    - adds under tensor products;
    - does not increase under linear maps acting at one point;
    - is a soft maximum on direct sums.

    A shared index on a set `I` of points, of dimension `d`, has geometric value `Δ(I)·log d`, where `Δ(I)` is half
    the perimeter of the convex hull of `I` (its mean width). This builds on Strassen's asymptotic spectrum of tensors
    (1988), through OpenAI's November 2026 paper on its geometry.
  - **The local functionals and the comparison.** The local functional at a prime `p` uses the valuation at a scale
    `λ`. The comparison bounds the total expected local loss by `λ` times an archimedean height, so it is a product
    formula for tensors. For an integer matrix with Smith factors `d_j` and rank `q` it reads
    `Σ_p log(q / Σ_j |d_j|_p^λ) ≤ λ·log‖T‖_F`, and for a scalar it is the product formula.
  - **The use.** The functionals replace the determinant, or the auxiliary polynomial, in a field-trace argument of
    Liouville type: a nonzero integer divisible by `2^q` has size at least `2^q`. The ERH paper takes the
    Stepanov–Bombieri method as its model, with a tensor in place of a determinant.
  - **The overlap with this package** is the product formula and the Smith form.
    - The volumes here are exact adelic identities (Tamagawa numbers, masses). Arithmetic tensor geometry gives
      adelic inequalities for heights.
    - On the supersingular lattice `X`, a matrix, its local measurements reduce to the Smith form. At all 13 levels
      the Smith form is `diag(1, …, 1, num((p − 1)/12))`, so the discriminant group is cyclic, as Mazur's component
      group is (`component_group_check.py`).
    - The new content of the papers is for tensors with three or more indices, where there is no Smith form. The
      sections read contain no theta series, Brandt matrices or buildings.
  - **Status.** The preprints are unrefereed. OpenAI's Lean guides give comparator statements for:
    - Schanuel's conjecture, abc and Vojta;
    - ERH for Dedekind zeta functions, with RH and GRH for primitive Dirichlet characters;
    - Beal and Fermat.

    Guide 382 says the general tensor bounds of the paper on arithmetic tensor geometry are not formalised.

## 7. Ramanujan's `Δ`: the weight-12 column (added 16 Dec 2026)

`L(Δ, s) = Σ τ(n) n^{−s}`, with `Λ(Δ, s) = (2π)^{−s}Γ(s)L(Δ, s)`. What the corpus has, and the matching statement
for an elliptic curve `E` of prime conductor `p`:

| `Δ`, weight 12, level 1 | `E`, weight 2, level `p` | Corpus for `Δ` |
|---|---|---|
| Euler product (Mordell); `Λ(Δ, s) = Λ(Δ, 12 − s)` (Hecke) | Euler product; functional equation with root number | `RamanujanTau/Basic` (`ramanujanTau_isMultiplicative`); `Λ_delta_symm` |
| `τ(m)` from class numbers: `Σ_t P₁₂(t, m) H(4m − t²) = −2τ(m) − λ₁₁(m)` (Eichler–Selberg) | `a_m` from the Brandt traces and the refined class numbers `H_p` (1.308) | `Hub/TauTermByTerm` (primes) |
| Two periods: the odd values `Λ(1), Λ(3), …` and the even values `Λ(2), Λ(4), …` each lie on one line over `ℚ` (Manin 1973) | `L(E, 1)/Ω₊ ∈ ℚ` (Manin–Drinfeld) | `DeltaCriticalValuesPos`: `691 Λ(1) = 1620 Λ(3)`, `14 Λ(5) = 9 Λ(3)`, all `L(Δ, n) > 0` |
| `⟨Δ, Δ⟩ = (225/2048) Λ(Δ, 2) Λ(Δ, 3)`, the Petersson norm as a product of the two periods (Haberland; Kohnen–Zagier 1984) | `4π²⟨f, f⟩ = deg φ_E · c² · area(E(ℂ))`, with `c` the Manin constant (Zagier 1985) | `peterssonInner_discriminant` (`RankinSelberg/SturmZagier`) |
| `L(Δ ⊗ χ_D, 6) ∝ c(D)²` for every fundamental `D > 0`, with `c` from a form of weight 13/2 (Kohnen–Zagier 1981) | `L(E ⊗ χ_D, 1) ∝ c(D)²` with weight 3/2 (Waldspurger, Tunnell), or `∝ ⟨φ_E, c_D⟩²` (Gross) | `kohnenZagierDeltaAllD` (`ShimuraKohnen/KohnenZagierPosAllD`) |
| Eisenstein congruence `τ(ℓ) ≡ 1 + ℓ¹¹ (mod 691)`, where 691 is the numerator of the constant term `ζ(−11)/2` of `E₁₂` | Eisenstein congruence modulo `n = num((p − 1)/12)`, the constant term `(p − 1)/24` of the weight-2 Eisenstein series of level `p`, which is the mass (Mazur 1977) | `ramanujanTau_congr` |
| Ribet's class: `691` divides the order of a Selmer group, the `ω⁻¹¹`-part of `Cl(ℚ(μ₆₉₁))` (Ribet 1976) | `#E(ℚ)_tors` and `c_p` divide `n` and come from the cuspidal and component groups (Mazur; Emerton 2003: `c_p = #E(ℚ)_tors` for the optimal curve) | `GaloisSelmer/RibetDelta` (`le_natCard_selmerH1_delta`) |
| Bloch–Kato's conjecture for the motive of `Δ` at its critical points | BSD | — |

**The 691 in the periods (checked exactly, `scripts/numerics/volumes/delta_period_check.py`).** PARI's level-1 modular
symbols give the two period polynomials of `Δ` exactly:
- `36x¹⁰ − 691x⁸ + 2073x⁶ − 2073x⁴ + 691x² − 36`, with `2073 = 3·691`;
- `4x⁹ − 25x⁷ + 42x⁵ − 25x³ + 4x`.

Read as ratios of `Λ`-values, they reproduce the corpus's Lean relations `691 Λ(1) = 1620 Λ(3)` and
`14 Λ(5) = 9 Λ(3)` and the symmetry `Λ(s) = Λ(12 − s)`, and give `Λ(2) : Λ(4) : Λ(6) = 48 : 25 : 20`. The Eisenstein
prime 691 appears in the `L`-values themselves (Manin). In weight 2 the same happens through BSD: at prime level
`L(E, 1)/Ω = #Ш/#E(ℚ)_tors` (§1, item 5), and `#E(ℚ)_tors` divides the Eisenstein modulus `n`.

**One number in four places.** The numerator 691 of `ζ(−11)` appears in:
- the rank-16 mass (§4);
- the constant term of `E₁₂`;
- Ramanujan's congruence;
- the period polynomial of `Δ`.

The numerator `n` of `(p − 1)/12` appears in:
- the mass at level `p`;
- the constant term of the level-`p` Eisenstein series;
- the Eisenstein congruence;
- the component group, as the discriminant of the supersingular lattice (§6);
- the torsion of `J₀(p)`, which bounds `#E(ℚ)_tors` in the BSD formula.

**V12 (checked exactly, 16 Dec 2026).** At all 13 generated levels, and for every prime `ℓ ≤ 37` with `ℓ ≠ p`,
the Brandt matrix `B(ℓ)` acts on the discriminant group `ℤ/n` of the supersingular lattice `X` as multiplication by
`1 + ℓ`. That makes 921 checks, in `scripts/numerics/volumes/eisenstein_lattice_check.py`. It reads the Gram matrices
from the Lean modules and computes representation numbers with PARI. A negative control with `2 + ℓ` fails at once.
This is Mazur's Eisenstein ideal in lattice form: `X^#/X` is the Eisenstein quotient, of order `n`.
- **What it does not give.** It does not give `#E(ℚ)_tors` on its own: passing from the lattice to rational points
  needs Mazur's identification of the cuspidal group with `J₀(p)(ℚ)_tors`, which is not formalised.
- **For T018.** Per-curve torsion certificates are already cheap, so this is structure, not a shortcut. In Lean the
  statement is decidable at each level from the generated data.

## 8. Divisor sums: the Eisenstein half of every count (added 16 Dec 2026)

The owner asked where the divisor sums `σ_k` sit relative to the present work, given Ramanujan's congruences. In
every count the corpus has made this week, a theta series of a lattice splits into an Eisenstein half and a cusp
half:
- The **Eisenstein half** has divisor sums as coefficients and a constant term that is a value of `ζ` at a negative
  integer. It carries the masses, class numbers and local counts.
- The **cusp half** carries the `L`-values, Ш and the heights.
- The two halves are congruent modulo the numerator of the Eisenstein constant term.

This is classical: Siegel–Weil for the split, and Ramanujan, Mazur, Ribet and Herbrand–Ribet for the congruences.
The checks below show that our own numbers sit exactly on it.

**Where `σ` enters.**

| Our object | Its Eisenstein half | Lean or check |
|---|---|---|
| Brandt module at prime `p` | eigenvector `(1/w_i)`, with `B(m)`-eigenvalue `σ_p(m)` | `ClassList.row_sum` (1.316) |
| Mass of `B_{p,∞}` | constant term `(p − 1)/24 = −ζ(−1)(p − 1)/2` | `complete_unconditional` (1.316) |
| Ideals of norm `ℓ^a` | `σ(ℓ^a)`, the lattices of the Bruhat–Tits tree | `LocalCountUniform` (1.316) |
| Gross's vector `e_i(D)` | `Σ_i e_i(D)/w_i = 2h(D)/u_D`, a coefficient of Zagier's weight-3/2 Eisenstein series | `eisenstein_congruence_check.py` |
| `θ_{E₈}`, `θ_{E₈⊕E₈}`, `θ_{D₁₆⁺}` | `E₄ = 1 + 240Σσ₃(n)qⁿ`, and `E₈` in rank 16 | §4 |
| Ramanujan's `Δ` | `τ(n) ≡ σ₁₁(n) (mod 691)` | §7; Ribet's class in `GaloisSelmer/` |

**The congruence at weight 2** (`scripts/numerics/volumes/eisenstein_congruence_check.py`; 85 exact checks).
- Let `m(ψ)` be the largest `m` with `w_iψ_i` constant mod `m`, that is, the largest `m` with
  `ψ ≡ c·(1/w_i) (mod m)`. At all 14 eigenlines of the 13 generated levels, `m(ψ) = #E(ℚ)_tors`.
- `m(ψ)` divides `num((p − 1)/12)`, and `a_ℓ(E) ≡ 1 + ℓ = σ₁(ℓ) (mod m(ψ))` for every prime `ℓ < 200`.
  - Examples: 11 gives 5 (`ψ ≡ 2·(1/w)`), 17 gives 4, 19 gives 3, and 73, 89b and 113 give 2.
  - Where the torsion is trivial (43, 53, 61, 67, 109, 163, 197), the prime factors of `num((p − 1)/12)` belong to
    eigenforms that are not rational.
- This is Mazur's Eisenstein ideal (Mazur 1977), the weight-2 form of Ramanujan's `τ ≡ σ₁₁ (mod 691)`. In both,
  the modulus divides the numerator of the Eisenstein constant term: `(p − 1)/12` at level `p` and weight 2, and
  `ζ(−11) = 691/32760` at level 1 and weight 12.
  - The same 691 is the numerator of the rank-16 mass in §4:
    `691/277667181515243520000 = 1/(2|W(E₈)|²) + 1/(2¹⁵·16!)`, because Siegel's mass is a product of Bernoulli
    numbers and `B₁₂ = −691/2730`.
  - So the volume (§4) and the congruence modulus (§7) are the same number at weight 12.

**Gross's sums are the cusp half of a class number.**
- At all 71 prime-discriminant pairs of 1.315, the Eisenstein half of Gross's vector is
  `Σ_i e_i(D)/w_i = 2h(D)/u_D` (Eichler; Gross 1987, §1).
- The cusp half `s = Σ_i ψ_i e_i(D)` is congruent to it: `s ≡ c·2h(D)/u_D (mod #E(ℚ)_tors)`.
- The square of `s` gives the BSD numerators of the curve and its twist. At all 63 pairs with `s ≠ 0`
  (`scripts/numerics/gross_prime/gross_sha_lookup.gp`; `Ш_an` rounded, so looked at rather than asserted):

  `(s/2)² = Ш(E)·c(E)·Ш(E^D)·c(E^D) / (#E(ℚ)_tors·#E^D(ℚ)_tors²)`.

  - Nine twists have `Ш_an(E^D) = 9`, all with `s = ±6`: (11, −67), (73, −31), (73, −59), (89, −23), (89, −83),
    (89, −127), (113, −59), (113, −71) and (113, −107).
  - One twist, (67, −103), has `Ш_an = 4`, with `s = 8`.
  - So a count of vectors in ternary forms detects a Tate–Shafarevich group of order 9. This is Waldspurger's
    theorem through Gross's formula, the mechanism of Tunnell's theorem for the congruent number curves.
  - The identity follows from 1.315 together with 1.314(5), Zagier's degree formula and BSD for `E` and `E^D`.
    Read the other way, it predicts `#Ш(E^D)` exactly from a lattice count.

**What this says about the governing structure.**
- The divisor-sum half is simple and explicit. Siegel–Weil makes it a genus average, and it gives every volume,
  mass, class number and local count in the corpus.
- It does not determine the cusp half. It fixes the cusp half modulo the congruence modulus, which is the
  torsion at weight 2 and 691 at weight 12.
- The BSD quantities live in the cusp half and are measured against the Eisenstein half:
  - `L(E, 1)/Ω` is the cusp part of a modular-symbol count;
  - `#Ш(E^D)` is `(s/2)²` up to local factors;
  - the torsion is the congruence between the two halves.
- So the arithmetic of lattices with divisor-sum representations is the frame, and BSD is a statement about the
  deviation from it. The deviation is controlled by the frame only modulo the numerators of Bernoulli numbers.

## 9. Ramanujan's partition congruences from binary lattices (added 16 Dec 2026)

Ramanujan's congruences `p(5n + 4) ≡ 0 (mod 5)`, `p(7n + 5) ≡ 0 (mod 7)` and `p(11n + 6) ≡ 0 (mod 11)` (Ramanujan
1919, and 1921 posthumously for 11) are of a different kind from `τ ≡ σ₁₁ (mod 691)` (§8). They are not congruences
between a cusp form and an Eisenstein series of the same weight. They come from theta series of the two lattices
`ℤ[ρ]` and `ℤ[i]`, and from the prime being inert in them. All of the following is classical: Jacobi's triple
product, Winquist (1969), Macdonald (1972) and Serre (1985) on lacunary powers of `η`. The checks are in
`scripts/numerics/volumes/partition_lattice_check.py` (21 exact checks).

1. **Reduction to `η^{ℓ−1}`.** Write `δ = (ℓ² − 1)/24`, which is 1, 2 and 5 for `ℓ` = 5, 7 and 11. Since
   `(1 − qⁿ)^ℓ ≡ 1 − q^{ℓn} (mod ℓ)`, the power `Δ^δ = q^δ∏(1 − qⁿ)^{ℓ²−1}` is congruent mod `ℓ` to two things:
   - `q^δ∏(1 − q^{ℓ²n})·Σ p(m)q^m`;
   - `η(z)^{ℓ−1}η(ℓz)^{ℓ−1}`.

   So the partition congruence at `ℓ` says that the coefficients of `η^{ℓ−1}` on one residue class mod `ℓ`
   vanish mod `ℓ`.
2. **`η^{ℓ−1}` is a binary theta series with a harmonic polynomial.** Each identity below is checked to `q^7000`.

   | `ℓ` | Series | Lattice | Harmonic | Newform |
   |---|---|---|---|---|
   | 5 | `η(6z)⁴ = Σ_{a≡1 (3), a≢b (2)} a·q^{a²+3b²}` | `ℤ[√−3] ⊂ ℤ[ρ]` | degree 1 | 36a1, `y² = x³ + 1` |
   | 7 | `η(4z)⁶ = ½Σ_{a odd, b even} (a² − b²)q^{a²+b²}` | `ℤ[i]` | degree 2 | `ψ²` of `E_i`, the cusp part of `L(H²(E_i×E_i))` |
   | 11 | `η(12z)¹⁰ = −⅙Σ_{a≡1 (6), b≡2 (6)} ab(a² − b²)q^{a²+b²}` | `ℤ[i]` | degree 4 | Winquist; Macdonald for `B₂` |

   The degree-4 polynomial `ab(a² − b²)` is the product of the positive roots of `B₂`, and `dim B₂ = 10`. In
   Macdonald's identities `η^{dim 𝔤}` is a theta series of the root lattice of `𝔤` weighted by Weyl's dimension
   polynomial; rank 2 gives the binary cases.
3. **Inertness.** The prime 5 is inert in `ℚ(√−3)`, and 7 and 11 are inert in `ℚ(i)`. A lattice vector whose norm is
   divisible by `ℓ` is then divisible by `ℓ`, so the harmonic polynomial is divisible by `ℓ^{deg}`. The coefficient
   is exactly 0 when `ℓ ∥ n` and 0 mod `ℓ^{deg}` when `ℓ² ∣ n`. This is the whole proof once item 2 is known.
4. **Why exactly 5, 7 and 11.** The prime `ℓ` needs `η^{ℓ−1}` to be a binary theta series. By Serre's theorem the
   even powers `η^r` of that kind are `r ∈ {2, 4, 6, 8, 10, 14, 26}`, and `ℓ − 1 = r` with `ℓ ≥ 5` prime leaves
   `ℓ ∈ {5, 7, 11}`. At 13 the congruence fails at once: `p(6) = 11`. Ahlgren and Boylan (2003) proved that no
   other prime has a congruence `p(ℓn + β) ≡ 0 (mod ℓ)`.
5. **The divisor-sum route exists only at 5 and 7.**
   - `τ(n) ≡ nσ₁(n) (mod 5)`, `τ(n) ≡ nσ₃(n) (mod 7)` and `Δ² ≡ θ(E₄Δ − E₄/2) (mod 7)` put `Δ` and `Δ²` in the
     image of `θ = q d/dq`, which `U_ℓ` kills mod `ℓ`.
   - These are Eisenstein congruences at the exceptional primes of `Δ` (Swinnerton-Dyer: 2, 3, 5, 7, 23 and 691).
   - At 11 there is none: `τ(p) ≡ p^a + p^{11−a} (mod 11)` fails for every `a`. Instead `Δ ≡ η(z)²η(11z)² (mod 11)`,
     the newform of 11a1.

Our objects in this picture:
- The mod-7 congruence lives on `η(4z)⁶ = ½Σα²q^{Nα}`, the form of the central object (`trace_H2_eq_eta`, S62).
- The mod-5 congruence lives on 36a1, the sextic twist family of `E_ρ`.
- The mod-11 congruence passes through `Δ ≡ f_{11a1}`, our first level.

## 10. Matrices, sums of squares and colored partitions: one picture (added 16 Dec 2026)

The owner asked for more checks on how §8 and §9 extend: partitions on one side, representations as sums of squares
on the other. He also asked whether the BSD tests are matrix multiplication. Everything below is classical
(Eichler, Jacobi, Liouville, Glaisher, Ramanujan, Siegel, Kiming–Olsson, Boylan). The checks show where our objects
sit in it.

**1. The Hecke algebra is matrix multiplication** (`brandt_matrix_hecke_check.py`; exact, at all 13 generated levels).
- The Brandt matrices are `B(m)_{ij} = #{x ∈ I_i⁻¹I_j : nrd(x) = m}/#O_j^×`. Here they are recomputed by PARI's
  `qfrep` from the Gram matrices in `TernarySplit/Q{p}Theta*.lean`, to `m = 120`.
- They satisfy the Hecke relations as matrix products: `B(m)B(n) = Σ_{d∣(m,n), p∤d} d·B(mn/d²)`. That is 363
  relations at each level.
- Their row sums are `σ(m)` with the `p`-part removed (the Eisenstein eigenvalue), and `w_jB_{ij} = w_iB_{ji}`.
- `charpoly B(ℓ) = (x − ℓ − 1)·charpoly(T_ℓ on S₂(Γ₀(p)))` for every prime `ℓ < 30`.
- In Lean the eigenlines are matrix–vector statements, `bQ ℓ *ᵥ ψ = a_ℓ • ψ` (`TernarySplit/Q{p}Eigen`), with
  `LineCert` kernel certificates. The regulator is a determinant of a height matrix, and 2-descent is linear
  algebra over `𝔽₂`.
- The divisor sums are the eigenvalues of these matrices on one vector. Everything about `E` is in their other
  eigenvectors.

**2. Sums of `k` squares: `θ^k` = divisor-sum part + cusp part** (`sums_of_squares_split.gp`; asserted for
`k = 2, 4, …, 32`).
- For `k ≤ 8` there is no cusp part. These are Jacobi's formulas, pure divisor sums.
- From `k = 10` on there is a cusp part. The two parts are congruent modulo the denominator of the divisor-sum part,
  and that denominator is exactly the numerator of the Eisenstein constant term:
  - for `w = k/2` even, the numerator of `(2^w − 1)B_w/w`: 17, 31, **691**, 43·127 and 257·**3617** at
    `k = 16, 20, 24, 28, 32` (1 at `k = 12`);
  - for `w` odd, the Euler number `|E_{w−1}|`, which is `2L(1 − w, χ₋₄)` up to sign: 5, 61, 1385, 50521,
    2702765 and 199360981 at `k = 10, 14, …, 30`.
- `k = 24` is Ramanujan's formula for `r₂₄` with its 691, the same prime as `τ ≡ σ₁₁`.
- The first two cusp parts are our objects:
  - `k = 10`: the cusp part is `(8/5)Σ_{α∈ℤ[i]} α⁴q^{Nα}` (Liouville), the Hecke character `α⁴` of `ℤ[i]`.
  - `k = 12`: the cusp part is `16η(2z)¹²`, the weight-6 newform of level 4.

**3. Colored partitions: every congruence `p_r(ℓn + β) ≡ 0 (mod ℓ)` for `ℓ ≤ 61`** (`colored_partition_search.py`,
`nonordinary_check.gp`).
- Here `Σp_r(n)qⁿ = ∏(1 − qⁿ)^{−r}`. Modulo `ℓ`, the congruence for `p_r` is the vanishing of the coefficients
  of `η^s`, `s ≡ −r (mod ℓ)`, on one residue class. So the search covers all `r` at once.
- **It finds 540 congruences** (`n ≤ 4000`). 537 are predicted by the lattice rule, and no prediction fails:
  - `s = 1` (Euler) and `s = 3` (Jacobi): theta series of the rank-one lattice `ℤ`, on non-residue classes;
  - `s = 4, 8, 14`: theta series of `ℤ[ρ]` (`η⁸` is Macdonald's identity for `A₂`, `η¹⁴` for `G₂`), at
    `ℓ ≡ 2 (mod 3)`;
  - `s = 6, 10`: theta series of `ℤ[i]`, at `ℓ ≡ 3 (mod 4)`;
  - `s = 26`: at `ℓ ≡ 11 (mod 12)`, inert in both fields.
- On the binary classes the coefficients are exactly 0 at `ℓ ∥ n` (47 pairs `(ℓ, s)` checked).
- **The three leftovers** are where `η^s` has no CM but is non-ordinary at `ℓ`:
  - `η(2z)¹²` at 19: `a(19) = 836 = 44·19`, so `p₇(19n + 9) ≡ 0 (mod 19)`;
  - `η(4z)¹⁸` at 23: `1242 = 54·23`;
  - `η(12z)²²` at 61.
- **The rule behind all of them.** The class `24β + s ≡ 0 (mod ℓ)` is a congruence exactly when `T_ℓ η^s ≡ 0
  (mod ℓ)`, that is, when `η^s` is non-ordinary at `ℓ` (`U_ℓ ≡ T_ℓ` mod `ℓ` in weight ≥ 2).
  - At the CM cases `T_ℓ η^s = 0` exactly. The CM form is supersingular at the inert prime.
  - At the three sporadic cases `T_ℓ η^s` vanishes only mod `ℓ`. `charpoly T_ℓ` has `x^m` mod `ℓ`, and the form
    lies in that part.
- Ramanujan's congruence mod 5 is thus the supersingular reduction of `y² = x³ + 1` (36a1) at 5, the same notion as
  the supersingular points that make up our Brandt modules.

**4. The two sides meet at the same forms.**
- `η(2z)¹²` is both the cusp part of `r₁₂` and the form behind the sporadic congruence at 19.
- The Hecke character `α⁴` of `ℤ[i]` is the cusp part of `r₁₀`. Its theta series with a congruence condition mod 6,
  `η(12z)¹⁰ = −⅙Σ ab(a² − b²)q^{a²+b²}`, gives Ramanujan's congruence mod 11.

So there are three pieces of the picture:
- The divisor-sum (Eisenstein) part is the average over a genus. It is the eigenvalue of the Hecke matrices on the
  constant vector, and it is congruent to the cusp part modulo Bernoulli and Euler numerators: 691 for `r₂₄` and
  `τ`, torsion for `E`.
- The partition congruences sit on the other eigenvalues: they hold exactly where `T_ℓ` is 0 mod `ℓ`.
- The lattices `ℤ[ρ]` and `ℤ[i]` supply the forms whose `T_ℓ` vanishes at a whole half of the primes.

## 11. Non-ordinary primes: Leech, `E₈`, `M₂₄`, and the gaps (added 16 Dec 2026)

`Δ` is non-ordinary at `ℓ` (`τ(ℓ) ≡ 0 (mod ℓ)`) for `ℓ = 2, 3, 5, 7, 2411` and `7758337633` (the last found by
Lygeros and Rozier, 2010), and at no other prime below about 10¹⁰. The owner asked whether our corpus makes sense of
these primes, whether they are "exactly missing", and whether the Leech lattice is the structure to use. Checks:
`scripts/numerics/volumes/nonordinary_leech_check.gp` (parts 1–7, all asserted) and `nonordinary_mirror_search.py`
(asserted).

**1. Leech and `E₈³`: `Δ` is the difference of two lattices of one genus.**
- `θ_Λ = E₄³ − 720Δ = E₁₂ − (65520/691)Δ`, checked to `q¹⁵⁰⁰`. The shells have sizes 0, 196560, 16773120 and
  398034000, and every shell size is divisible by 65520.
- For any Niemeier lattice `N` with `R_N` roots, `θ_N = E₄³ + (R_N − 720)Δ`. So `τ(n) = (r_{E₈³}(n) − r_Λ(n))/720`:
  `Δ` counts how the Leech lattice, which has no roots, differs from `E₈³`, which has 720.
- The congruence `τ ≡ σ₁₁ (mod 691)` is the integrality of the Leech shells. It is already a Lean theorem
  (`S47/LatticeCongruence`, `ramanujanTau_modEq_of_leech`).
- For `ℓ ≥ 7`, `Δ` is non-ordinary at `ℓ` exactly when `r_Λ(ℓ) ≡ r_{E₈³}(ℓ) (mod ℓ)`: the two lattices have equally
  many vectors of norm `2ℓ` modulo `ℓ`. For `ℓ ≤ 10⁵` this happens at 7 and 2411 only.
- `τ(2411) = 2411·1883882662835292`, and the cofactor is `150 (mod 2411)`.

**2. `E₈`: non-ordinary means an 8-design modulo `ℓ`.** For a root `r`, the eighth moment over the shell of norm `2n` is

`S₈(n) = Σ_{x·x = 2n} ⟨r, x⟩⁸ = 480 n⁴σ₃(n) + 144 τ(n)`.

It is checked by enumerating the `E₈` shells for `n ≤ 11`. So for `ℓ ≥ 5`, `Δ` is non-ordinary at `ℓ` exactly when
`ℓ ∣ S₈(ℓ)`: the shell of norm `2ℓ` is an 8-design modulo `ℓ`. The observed residues are `S₈(5) ≡ 0`, `S₈(7) ≡ 0`
and `S₈(11) ≡ 1`. (`τ(n) = 0` would make the shell an exact 8-design; Lehmer's question in this form is
Venkov's and de la Harpe–Pache's.)

**3. `M₂₄` explains 2, 3, 5 and 7.**
- The primes with `(ℓ + 1) ∣ 24` are 2, 3, 5, 7, 11 and 23, the primes of `|M₂₄|`. Each has an element of order `ℓ`
  with cycle shape `1^a ℓ^a`, `a = 24/(ℓ + 1)`.
- `Δ ≡ η(z)^aη(ℓz)^a (mod ℓ)` (Frobenius on `(1 − x)^ℓ`; PHYSICS-LINKS, S50). That form is a newform of level `ℓ`
  and weight `a`, so `|a_ℓ| = ℓ^{(a−2)/2}` or `ℓ^{(a−1)/2}`, and `τ(ℓ) ≡ a_ℓ (mod ℓ)`.
- Hence `Δ` is non-ordinary at `ℓ` exactly when the weight is at least 3:
  - `ℓ` = 2, 3, 5, 7, with weights 8, 6, 4, 3 and `a_ℓ` = −8, 9, −5, −7;
  - ordinary at 11 (weight 2, 11a1, `a₁₁ = 1`) and at 23 (weight 1, `a₂₃ = 1`).
- So the four small non-ordinary primes are the primes of `M₂₄` whose cycle-shape form has weight at least 3. This
  is the Leech-lattice structure, which carries `Co₀ ⊃ M₂₄`.

**4. The gaps: Hida's balance.**
- For each prime `ℓ`, the number of `ℓ`-ordinary eigenforms in `S_k(SL₂(ℤ))` (over `𝔽̄_ℓ`) depends only on `k mod (ℓ − 1)`.
  This is Hida's theory, checked for `ℓ ≤ 31` and `k ≤ 140`.
- Over one period of weights it sums to `(g₀(ℓ) + g₁(ℓ))/2`, where `g₀` and `g₁` are the genera of `X₀(ℓ)` and
  `X₁(ℓ)`. Checked for `ℓ ≤ 31`.
- For `ℓ = 2, 3, 5, 7` both genera are 0. There is no weight-2 cusp form of level `ℓ` at all, so every level-one
  form of every weight is non-ordinary there: these gaps are exactly empty spaces.
- **The balance identity.** `Σ_{4 ≤ k ≤ ℓ+1, k even} dim S_k(SL₂(ℤ)) = (g₀(ℓ) + g₁(ℓ))/2` for every prime
  `5 ≤ ℓ ≤ 3000`. With the periodicity, it reads:
  - the number of non-ordinary level-one forms of weight `≤ ℓ + 1` equals the number of ordinary slots in weight 2
    on `Γ₁(ℓ)` that are missing;
  - the count is perfectly balanced, and a non-ordinary prime is precisely a place where one slot is empty.
- At 2411 the empty slot is the character `ω^{±10}` of `S₂(Γ₁(2411))`.

**5. The palindrome: gaps come in mirror pairs** (`nonordinary_mirror_search.py`, all primes `11 ≤ ℓ ≤ 600`, exact
mod `ℓ`).
- There are 56 non-ordinary pairs `(ℓ, k)` with `12 ≤ k ≤ ℓ + 1`. The `1/ℓ` heuristic gives 47.4.
- At every one of the 27 primes, each non-ordinary weight `k` has its mirror `ℓ + 3 − k`, with the same
  multiplicity. Examples: 59 → 16 and 46; 79 → 38 and 44; 107 → 28 and 82.
- At `ℓ = 229` and `257` a gap sits at the centre `k = (ℓ + 3)/2` and has multiplicity 2.
- This is Jochnowitz's theta cycle: a non-ordinary form of weight `k` is `θ^{k−1}` of a form of weight
  `ℓ + 3 − k` modulo `ℓ`. For `Δ` at 2411 it predicts a non-ordinary level-one form of weight 2402.

**6. Ogg's primes.** Every supersingular `j`-invariant of characteristic `p` lies in `𝔽_p` exactly for
`p ∈ {5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}` (checked for `p ≤ 400`), the primes ≥ 5 of the Monster
(Ogg, 1975). The number of supersingular `j` is the class number `h` of our Brandt modules. So of our 13 generated
levels, 11, 17 and 19 are Monster primes and the others are not.

**What this says about 2411.**
- The small non-ordinary primes have structure: 2, 3, 5 and 7 are explained three ways (`M₂₄` cycle shapes of weight
  ≥ 3, empty weight-2 spaces, Eisenstein congruences `τ ≡ n^aσ_b`).
- 2411 is not explained by any lattice of the `ℤ[i]` or `ℤ[ρ]` kind. For `ℓ ∉ {2, 3, 5, 7, 23, 691}` the image
  of `ρ̄_{Δ,ℓ}` contains `SL₂(𝔽_ℓ)` (Swinnerton-Dyer), so `Δ` is congruent to no CM form modulo 2411.
- What 2411 is, in our terms:
  - an equality of Leech and `E₈³` shell sizes mod 2411;
  - an `E₈` shell that is an 8-design mod 2411;
  - one empty ordinary slot in `S₂(Γ₁(2411))`, mirrored at weight 2402.
- Its position is consistent with chance: 56 events against 47.4 expected up to 600, and the `1/ℓ` heuristic
  expects about 2.3 non-ordinary primes for `Δ` between 11 and 10¹⁰, where 2 are known.

## 12. Triangles, Platonic solids, and the two corners of the modular triangle (added 16 Dec 2026)

The owner asked whether the Platonic solids correspond directly to our curves, and whether integers arise from a
membrane of volume 1 that changes volume when it is twisted or stretched. Checks:
`scripts/numerics/volumes/polyhedral_corners.py`, all asserted. It uses the Brandt data of `TernarySplit/` and the
Heegner routine of `scripts/numerics/rank_three/heegner_rank_three.gp`.

**1. The Platonic solids are modular curves** (Klein, *Lectures on the icosahedron*, 1884).
- The upper half-plane is tiled by the modular triangle, with angles `π/2`, `π/3` and `0` at `i`, `ρ` and the cusp
  (the `(2, 3, ∞)` triangle, of area `π − π/2 − π/3 = π/6`). Two of them make the fundamental domain of `SL₂(ℤ)`.
- Folding it up by `Γ(N)` gives the regular map `{3, N}` on `X(N)`: `F = μ/3` triangles, `E = μ/2` edges and
  `V = μ/N` vertices (the cusps), where `μ = |PSL₂(ℤ/N)|`.
- Euler's formula `V − E + F = 2 − 2g` is the genus formula of `X(N)`. Each face of `{3, N}` is centred at an image of
  `ρ` and made of six modular triangles (for `N = 5`, `20 × 6 = 120 = 2μ`).

| `N` | `μ` | `F, E, V` | genus | shape |
|---|---|---|---|---|
| 2 | 6 | 2, 3, 3 | 0 | dihedron |
| 3 | 12 | 4, 6, 4 | 0 | tetrahedron |
| 4 | 24 | 8, 12, 6 | 0 | octahedron |
| 5 | 60 | 20, 30, 12 | 0 | icosahedron |
| 6 | 72 | 24, 36, 12 | 1 | flat torus `{3, 6}` |
| 7 | 168 | 56, 84, 24 | 3 | Klein's quartic |
| 11 | 660 | 220, 330, 60 | 26 | `X(11)`, above `X₀(11) = 11a1` |

The group orders `24, 48, 120` of the owner's table are `2μ` for `N = 3, 4, 5`: the full symmetry groups, with
reflections (`S₄`, `S₄ × C₂`, `A₅ × C₂`). The binary groups of §12.4 have the same orders and are different groups. The flat tilings `{3, 6}`, `{6, 3}` and `{4, 4}` are the two lattices with extra symmetry, `ℤ[ρ]` and
`ℤ[i]` (the CM curves with `j = 0` and `1728`). Beyond them every `{3, N}` is hyperbolic. Each of our curves `X₀(N)`
is a quotient of `X(N)`, tiled by `μ₀(N)` copies of the fundamental domain, that is `2μ₀(N)` modular triangles
(`2(p + 1)` of them for prime `p`).
Every curve over a number field has such a triangulation (Belyi, 1979; Grothendieck's *dessins d'enfants*).

**2. Volume 1, and the integers as volume plus corners.**
- Lattices of area 1 in the plane, up to rotation and reflection, form exactly the modular triangle (area `π/6`).
  Up to rotation alone they form `SL₂(ℤ)∖ℍ`, two triangles glued along their edges, of area `π/3`. In Siegel's
  normalisation the volume of `SL₂(ℝ)/SL₂(ℤ)` is `ζ(2)`.
- Twisting and stretching a lattice moves it inside the triangle. Its corners `ρ` and `i` are the hexagonal and
  square lattices, the only ones with extra rotations. The third corner, the cusp, is the infinitely stretched
  lattice.
- Adding level `N` covers `SL₂(ℤ)∖ℍ` `μ₀(N)` times, so the area grows by an integer factor.

The integers then come out of Gauss–Bonnet, as an area plus corrections at the corners. For prime `p`:
- **genus.** `g(X₀(p)) = (p + 1)/12 − ε₂/4 − ε₃/3`. Here `(p + 1)/12` is the area in units of `4π`, and
  `ε₂ = 1 + (−4/p)` and `ε₃ = 1 + (−3/p)` count the corners.
- **class number.** For the definite quaternion algebra the volume is Eichler's mass `Σ 1/w_i = (p − 1)/12`, with
  `w_i = |O_i^×|/2` (equivalently `Σ 1/|O_i^×| = (p − 1)/24`, the normalisation of `MassFormula`). It is not an
  integer. The integer `h` is the mass plus the corner defects:
  `h = (p − 1)/12 + ½·[p ≡ 3 (mod 4)] + ⅔·[p ≡ 2 (mod 3)]`.

  The defects `½` and `⅔` are `1 − 1/w` for `w = 2, 3`. The class with `w = 2` is the square corner and the class
  with `w = 3` the hexagonal corner. Moreover `h = g + 1`
  (checked for every prime `5 ≤ p ≤ 400`).

**3. The corners decide the twists by `−3` and `−4`.** A corner is a CM point of discriminant `D = −3` (hexagonal) or
`D = −4` (square), so it enters the rank rule of 1.323 for the twist `E ⊗ χ_D`.
- **`p` inert in `ℚ(√D)`.** The corner is the supersingular class with extra units, and Gross's formula reads
  `L(E, 1)·L(E ⊗ χ_D, 1) = const·ψ_E(corner)²`. Checked at 12 curves on our 13 Brandt levels: `ψ_E(corner) = 0`
  exactly when `L(E, 1)·L(E^D, 1) = 0`.
  - At every curve of sign `−1` (43, 53, 89, 163, 197) the eigenvector vanishes at the corner.
  - At every curve of rank 0 it does not.
- **`p` split.** The corner is an elliptic point of `X₀(p)`: a vertex of the triangulation where the cone angle is
  `2π/3` (`D = −3`) or `π` (`D = −4`) instead of `2π`, so two modular triangles meet there instead of six or four. It is a Heegner point of discriminant `D`. Checked at 58 cases over
  59 isogeny classes of prime conductor up to 1000, plus 5077a1: the image `φ_E(corner)` is **torsion** exactly when
  `ord L(E) + ord L(E^D) ≥ 3`, which is Gross–Zagier. The torsion cases are:
  - rank-1 curves whose `−3` or `−4` twist has rank 2: 229, 277, 797 and 811;
  - every rank-2 curve: 389, 433, 571, 643, 709 and 997;
  - 5077a1 at both corners (rank 3).

So the two Platonic tori of the plane, hexagonal and square, sit inside every curve of prime level, either as a
special supersingular class or as a special vertex of the triangulation. Whether the curve's image of that corner is
zero, or a point of finite order, decides the rank of the twist by `−3` or `−4`.

**4. The binary polyhedral groups.**
- The finite unit groups of maximal orders in definite quaternion algebras are cyclic, dicyclic, or the binary
  polyhedral groups `2T ≅ SL₂(𝔽₃)` (24), `2O` (48) and `2I ≅ SL₂(𝔽₅)` (120). These are the central double covers
  of the rotation groups `A₄`, `S₄`, `A₅`. The owner's table has the same orders for a different reason: the full
  symmetry groups are the split extensions of the rotation groups by a reflection. The two families agree as numbers
  only.
- Over `ℚ` only `2T` occurs: it is the unit group of the Hurwitz order (`p = 2`), and its 24 elements are the
  vertices of the 24-cell and the roots of `D₄`.
- `2O` needs `ℚ(√2)`, and `2I`, the icosians, needs `ℚ(√5)`. With a twisted trace form the icosians are the `E₈`
  lattice, whose 240 roots are `2·120`.
- By the McKay correspondence `2T, 2O, 2I ↔ E₆, E₇, E₈`.
- The "24" of Eichler's mass `(p − 1)/24 = Σ 1/|O_i^×|` is `−2/ζ(−1)`, the constant term of `E₂`. At `p = 2` the mass
  is `1/24 = 1/|2T|`, the single Hurwitz class; in general the 24 is `−2/ζ(−1)`, not a group order. It is the same
  constant as the 24 of `Δ = η²⁴`, of `744 = 3·240 + 24` and of `SL₂(ℤ)^ab = ℤ/12` (doubled). The order of `S₄` is
  equal to it as a number only.

**5. The most stable configuration.** The precise form of "most stable" is minimal energy, not maximal entropy.
- In dimension 2 the hexagonal lattice minimises the theta function among lattices of area 1 (Montgomery, 1988).
- In dimensions 8 and 24, `E₈` and Leech are universally optimal: they minimise every completely monotone potential
  (Cohn–Kumar–Miller–Radchenko–Viazovska, Ann. of Math. 196 (2022)).
- Those proofs are built from modular forms: Viazovska's functions use `E₂`, `E₄`, `E₆`, `Δ` and theta series.
- The Voronoi cells are the hexagon (`A₂ = ℤ[ρ]`), the square (`ℤ[i]`), the rhombic dodecahedron (`A₃`), the
  24-cell (`D₄`, the Hurwitz order), and the cells of `E₈` and Leech.

**6. The function `j`: the corners, `E₈`, and the Monster.** Part 4 of `polyhedral_corners.py` checks these, all
asserted.
- **`j` is the triangle function.** `j` maps the modular triangle, with its sides glued, one to one onto the sphere,
  with `j(ρ) = 0`, `j(i) = 1728` and `j(cusp) = ∞`. These three values are the branch points of Belyi's theorem.
- **`j` is made from `E₈`.**
  - `j = E₄³/Δ`, where `E₄ = θ_{E₈}` is the theta series of `E₈`. So `j(ρ) = 0` because `θ_{E₈}` vanishes at the
    hexagonal corner. Likewise `j − 1728 = E₆²/Δ` vanishes at the square corner.
  - Expanding, `θ_{E₈}³/Δ = q⁻¹ + 744 + 196884q + 21493760q² + ⋯`.
  - The constant term is `744 = 3·240 + 24`: the roots of `E₈³` plus the 24 of `1/Δ`.
- **Moonshine.**
  - `196884 = 1 + 196883`, where `196883` is the smallest nontrivial representation of the Monster `M` (McKay,
    1978). Every coefficient of `j − 744` is the dimension of a natural representation of `M` (Conway–Norton, 1979).
  - The module is built from the Leech lattice (Frenkel–Lepowsky–Meurman, 1988). Borcherds proved the conjecture in
    1992.
- **Ogg's primes are a corner count.**
  - Fold `X₀(p)` by the Fricke involution `w_p`. By Riemann–Hurwitz,
    `genus(X₀(p)/w_p) = (genus(X₀(p)) + 1)/2 − ν/4`, where `ν` counts the fixed points of `w_p`. Those fixed points
    are new corners: the CM points of discriminant `−4p` and, when `p ≡ 3 (mod 4)`, `−p`. So
    `ν = h(−4p) + h(−p)·[p ≡ 3 (mod 4)]`.
  - The folded triangulation is a sphere (genus 0) exactly for the 15 primes dividing `|M|`: 2, 3, 5, 7, 11, 13,
    17, 19, 23, 29, 31, 41, 47, 59, 71 (Ogg, 1974, checked here for `p < 200`). Equivalently, for these primes every
    supersingular `j` lies in `𝔽_p`.
  - Conway–Norton explained this: for these `p` the Hauptmodul of `Γ₀(p)+` is a McKay–Thompson series.
  - 1.321 met the same primes through the non-ordinary primes of `Δ`.
- **Singular moduli and Gross–Zagier.**
  - At a CM point, `j` is an algebraic integer. `j((1 + √−163)/2) = −640320³ = −(2⁶·3·5·23·29)³`, and
    `e^{π√163} = 640320³ + 744 − ε` with `ε < 10⁻¹²`.
  - Every prime `> 3` in that factorisation is inert in both `ℚ(√−3)` and `ℚ(√−163)`. That is, the hexagonal corner
    and the CM point of discriminant `−163` reduce to the same supersingular class there.
  - This is Gross–Zagier, *On singular moduli* (J. reine angew. Math. 355 (1985)): the primes dividing
    `j(τ₁) − j(τ₂)` are those at which both CM curves are supersingular, and they are at most `D₁D₂/4`. That paper
    is the prototype of their height formula (1986), the hypothesis `GrossZagier` of 1.325.

So `j` connects the corners, `E₈` and the Leech lattice, the Monster, and the Gross–Zagier formula. The Monster
enters our curves only through the genus count and the coefficients of `j`. The singular moduli enter through the
same supersingular classes as the Brandt eigenvectors of §12.3.

**7. The four curves sit on the corners.** The four curves `E×0`, `0×E`, `Δ` and `Γ_i` span `NS(E_i × E_i)` (S43). Their
intersection matrix is `[[0,1,1,1],[1,0,1,1],[1,1,0,2],[1,1,2,0]]`, where `Δ·Γ_i = deg(1 − i) = 2`. Its determinant
is `−4`.
- The transcendental lattice `T`, the orthogonal complement of `NS` in the even unimodular lattice `H²(ℤ)`, is then
  an even positive definite binary lattice of determinant 4. The only one is `⟨2⟩²`: `ℤ[i]` with the form `2|z|²`,
  the square lattice.
- For `E_ρ × E_ρ` the fourth curve `Γ_ρ` has `Δ·Γ_ρ = deg(1 − ρ) = 3` and determinant `−3`. Its `T` is `A₂`, which
  is `ℤ[ρ]` with `2|z|²`, the hexagonal lattice.
- So at each corner the surface `E × E` built from the four curves carries the corner's own lattice as its
  transcendental part (Shioda–Mitani, 1974). This is where the exposition starts.
- What is special to the corners is that the fourth curve is the graph of an *automorphism* (degree 1, the stabiliser
  of the corner in `SL₂(ℤ)`). Every CM point gives `NS` rank 4.

Checked in part 5 of `polyhedral_corners.py`.
