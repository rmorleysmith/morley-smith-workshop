# Rank, curve genus and Siegel degree (STRUCTURES 1.302)

Written 15 Dec 2026, from a side discussion of three numbers: the rank `r` of `E(ℚ)`, the genus
`g₀` of `X₀(N)`, and the degree `g` of a Siegel modular form. It is checked against the corpus. Sources marked
"(recalled)" are from memory and have not been checked against the papers.

## 1. Three Gram matrices

| number | lattice or space | pairing | Gram matrix | determinant |
|---|---|---|---|---|
| `r` | `E(ℚ)/E(ℚ)_tors` | Néron–Tate height | `r × r` | the regulator `Reg(E)` |
| `g₀` | `H₁(X₀(N), ℤ)` | intersection form; Petersson on `S₂(Γ₀(N))` | period matrix in `ℍ_{g₀}` | the volume of `J₀(N)` |
| `g` | `g`-tuples in a lattice `L` | the form of `L` | the index `T` of a Fourier coefficient | `det T` |

The Siegel degree `g` is the size of the Gram matrix `T`. It is not the rank of a lattice. The common thread
is Gram matrices and their determinants:
- In the corpus, `Reg(E) = |det(neronTateGramMatrix)|` (Tau Ceti, `MordellWeil/Regulator/Basic.lean`), used for
  37a1 in `BSDLadder/BSD37LeadingCoeff.lean`.
- `OrbitalBocherer37.lean` proves the Cauchy–Binet identity `det Gram(v₁, v₂) = ⟨v₁ ∧ v₂, v₁ ∧ v₂⟩_{Λ²}`
  over `ℤ`. Read over `ℝ` with Néron–Tate heights, this identity is the rank-two regulator,
  `Reg = ĥ_{Λ²}(P₁ ∧ P₂)`. So the Klein/`Λ²` language of the level-37 work is also the language of rank-two
  regulators.

## 2. Two uses of Siegel space, which should not be conflated

- **`J₀(N)` as a point of `A_{g₀}`.** By Torelli, the Jacobian of `X₀(N)` is a principally polarised point
  of `Sp(2g₀, ℤ)\ℍ_{g₀}`. For example, `X₀(37)` is a double cover of both 37a1 (the quotient by `w₃₇`) and 37b1. So
  `J₀(37)` is a Jacobian (`χ₁₀ ≠ 0` there), and it is split by a `(2, 2)`-isogeny: it lies on a Humbert surface.
  The discriminant is `4` if the isogeny is as recalled, which is to be checked.
- **Theta and Yoshida lifts as functions on `ℍ₂`.** These have degree 2 at every level. At level 37 the two
  numbers coincide (`g₀ = 2`, Böcherer degree `2`), but this is a coincidence: at 73, `g₀ = 5` and the Yoshida
  degree is still 2.

The poles of `φ : X₀(N) → E` that T011–T014 meet form the fibre `φ⁻¹(O)`: the curve `X₀(N)` meets
`ker(J₀(N) → E)` under the Abel–Jacobi map based at `∞`. The fibre has `deg φ` points, and `φ` is unramified at the
cusps. At prime level the non-cuspidal poles are the `deg φ − 1` points other than `∞` when `T₀ = φ(0) ≠ O`, and
the `deg φ − 2` points other than `∞` and `0` when `T₀ = O`. The examples are 37b1 (one pole) and 67a1 (three).
So the quantity that governs the method is `T₀` (1.297, 1.300), not `g₀`.

## 3. Corrections to the side discussion

- Gross–Zagier is a statement over `K`: `L′(E/K, 1) = c · ĥ(y_K)`, with `L(E/K, s) = L(E, s) L(E^D, s)`. When the sign of `E` is `−1`, `L′(E/K, 1) = L′(E, 1) L(E^D, 1)`. Gross–Zagier does not equate `L′(E, 1)` itself with a height.
- The statement "`Θ^{(1)}` builds `f`" holds for definite quaternion lattices: `f` is the combination of the
  `θ_{L_i}` given by a Brandt eigenvector (Eichler, Gross 1987, recalled). That is the setting of the level-37
  work.
- The vanishing at 37a1 in `OrbitalBocherer37` (all `D < 0`, by the Klein isometry `Λ²L_C ≅ Λ²L_D`) is the
  lattice-level form of the sign `−1`.

## 4. The structure: degree, jets and order are three separate axes

1. **Restriction and `z`-jets** (restricting to diagonals and expanding in the off-diagonal variable): these give
   special **values** of other `L`-functions. Examples are Böcherer's sums, Ichino's pullback formula and Garrett's
   triple product (recalled). Root numbers force some of these values to vanish, which is the parity.
   - These values can detect `L(E, 1) = 0`. They cannot separate `r = 1` from `r = 2`.
   - At 389a1 the sign is `+1`, `L(E, 1) = 0`, and the rank is 2. There Gross's weight-`3/2` form and the Böcherer sums vanish
     exactly as at 37a1 (recalled).
   - The difference is the cause: a symmetry at 37 (sign `−1`, our Klein isometry), arithmetic at 389.
2. **The degree `g` matches codimension.** In Kudla's programme, generating series of special cycles of
   codimension `g` on orthogonal or unitary Shimura varieties are Siegel modular of degree `g`.
   - Modularity: Borcherds for `g = 1`; W. Zhang and Bruinier–Raum for higher `g` (recalled).
   - First derivatives of degree-`g` Eisenstein series give arithmetic degrees of these cycles: Kudla–Rapoport, Li–Zhang (recalled).
   - The Gross–Kudla–Schoen cycle (degree 3, codimension 2 on `X³`; Yuan–Zhang–Zhang, recalled) is an instance. It is still a first derivative, i.e. Beilinson–Bloch rank one.
   - *Qualification (E2, 15 Dec 2026).* "Degree `g` ↔ codimension `g`" holds on the orthogonal Shimura variety: on
     `X × X`, three special divisors meet in codimension 3 on the arithmetic model (Gross–Keating, recalled). It does
     not hold on the variety that carries the motive. There the codimension is fixed by the motivic weight `w`, as
     `(w + 1)/2`. The diagonal cycle on `Xⁿ` has codimension `n − 1`, and for `n` weight-2 forms `w = n`, so the two
     agree only at `n = 3`. What the degree does fix is the number of `H¹` factors: degree 3 is the first that builds a
     weight-3 motive such as `Ind(ψ_ρ³χ)` from weight-2 forms alone.
3. **The order of the `s`-jet is the rank.** `r = ord_{s=1} L(E, s)`, and the leading coefficient carries
   `Reg = det` of an `r × r` Gram matrix.
   - Over function fields the `r`-th derivative has a geometric meaning: Yun–Zhang (2017) show it is the
     self-intersection of Heegner–Drinfeld cycles on moduli of shtukas with `r` legs. Feng–Yun–Zhang's higher Siegel–Weil formula: the
     `r`-th derivative of the degree-`n` Siegel Eisenstein series at `T` is the degree of a special cycle on
     Hermitian shtukas with `r` legs (recalled).
   - In that theorem the degree `n` and the order `r` are **separate parameters**. This is the precise form of
     the side discussion's question. Over `ℚ` there are no "legs" (there is one characteristic), and no
     analogue is known.
   - The one existing route from modular forms to `Λ² E(ℚ)` is `p`-adic: Darmon–Lauder–Rotger's elliptic Stark
     conjecture. It equates `p`-adic iterated integrals of weight-one forms with `2 × 2` determinants of `p`-adic logarithms of
     points (recalled; a conjecture, proved in some cases).

## 5. The three proposed experiments

- **E1 (diagonal jets at 37b1, 37a1, 389a1).**
  - Prediction from §4: the `z`-jets see `L(E, 1) = 0` and the sign, not `r`. So 37a1 and 389a1 both vanish.
  - The sharp question is whether the vanishing at 389 has a lattice explanation like the Klein isometry at 37. The
    prediction is that it does not, because the sign is `+1`.
  - Feasible script-first: a maximal order of the quaternion algebra ramified at 389 has 33 left ideal classes. These fall into 22 types of maximal orders (correction, 15 Dec 2026: 33 counts ideal classes, not orders).
  - This calibrates 1.302 directly.
- **E2 (degree-3 Garrett pullback and the forced zero `L(ψ_ρ³ ⊗ χ₋₄, 2) = 0` at `E_ρ`, `BSD-ALL-GENERA.md` §3).**
  - Classical in shape: Garrett's integral, with the derivative given by Gross–Kudla–Schoen heights.
  - In the corpus it can be done at the level of statements, with the `L`-function identity for `f ⊗ f ⊗ f` of a CM form.
  - It is a rank-one (first-derivative) statement, axis 2 of §4.
- **E3 (a lattice dictionary in Lean).**
  - Most of it exists: Tau Ceti's `neronTateGramMatrix`, the corpus's Cauchy–Binet and Plücker identities, and
    `Hub/NullCone`.
  - What remains is to link them. One option is a lemma stating the rank-two regulator as a `Λ²`-Gram value, plus
    entries in `DICTIONARY`.

## 6. Results of the experiments (15 Dec 2026)

- **E3 (done; `RankLattice/`; STRUCTURES 1.302, update).**
  - Cauchy–Binet holds for two and for `r` vectors over any commutative ring, and the corpus's level-37 identity is its case `n = 4`.
  - In rank two, `Reg = ĥ(b₀)ĥ(b₁) − ⟨b₀, b₁⟩²`. In every rank, `Reg` is the exterior-power value of the Néron–Tate form.
  - `det Gram(Q) = [E(ℚ)/tors : ⟨Q⟩]²·Reg`.
  - For 389a1 the Gram determinant of `(0,0)` and `(−1,1)` is `index²·Reg`, with finite index. Saturation is not proved.
- **E2 (done; script `scripts/numerics/triple_product_rho_forced_zero.py`, about 100 s, every identity exact).**
  - **Objects.**
    - `E′ : y² = x³ − 16` is the `χ₋₄` twist of `E_ρ = 27a3`, with conductor 432.
    - `ψ_ρ³ ⊗ χ₋₄` is the newform `g = η(3z)⁸ ⊗ χ₋₄` of weight 4 and level 144. It is the only newform of `S₄(144)`
      with these coefficients. The `χ₁₂` row gives the same `g`.
  - **Factorisation.** `L(E′ × E′ × E′, s) = L(E_ρ × E_ρ × E′, s) = L(g, s)·L(E′, s − 1)³`.
    - Exact prime by prime: the `8 × 8` Kronecker characteristic polynomials agree for `5 ≤ p < 3000`.
    - Exact on Dirichlet coefficients for `n ≤ 3000`.
    - Also `Sym³V′ = Ind(ψ³χ′) ⊕ Ind(ψχ′)(−1)` and `Sym²V_ρ ⊗ V′ = Ind(ψ³χ′) ⊕ 2·Ind(ψχ′)(−1)`, where `χ′ = χ₋₄ ∘ N`.
  - **Signs.**
    - `g` has sign `−1`, exactly from its Atkin–Lehner eigenvalues; its central modular symbol is `0`.
    - `L(E′, 1) ≠ 0`: the symbol `{0, ∞}` is `−1`.
    - So the triple vanishes to order exactly 1 (numerically), with `L′(g, 2) = 2.22243207…`.
    - The local signs of the triple are `ε_∞ = −1`, `ε₂ = +1` and `ε₃ = +1`. The places where `ε_v = −1` form the set
      `{∞}`, which is incoherent; the nearby global algebra is `M₂(ℚ)`, i.e. modular curves.
    - The untwisted triple has signs `−1` at `3` and at `∞`: coherent, a definite algebra ramified at `{3, ∞}`, with
      `L ≠ 0`.
    - The twist changes the sign at `3`, not at `2`. `χ₋₄` is unramified at 3 with `χ₋₄(3) = −1`, and the conductor
      exponent of the triple at 3 is 11, which is odd.
  - **The cycle.**
    - `S₃` acts on `H¹(X)^{⊗3}` with the Koszul sign, so a symmetric cycle lands in `Λ³H¹(X)`. For `dim V = 2`,
      `Λ³(V ⊗ M) = Sym³V ⊗ Λ³M ⊕ (V ⊗ det V) ⊗ S₂₁M` (exact).
    - On `X₀(432)`, `E_ρ` occurs 5 times (oldforms from `d | 16`) and `E′` once.
    - So the `(E′, E′, E′)` part of the Gross–Kudla–Schoen cycle has no copy of `Ind(ψ³χ′)`, and the
      `(E_ρ, E_ρ, E′)` part has `dim Λ²M_ρ = 10` copies.
    - On `E′³` the count is `0`, consistent with Gross–Schoen.
    - The candidate is the image of `Δ_GKS` under `φ_ρ ∘ B_{d₁} × φ_ρ ∘ B_{d₂} × φ′` with `d₁ ≠ d₂`. It needs an
      oldform multiplicity of at least 2, not CM endomorphisms. This is a prediction.
  - **Reviewer's checks (PARI).** The rerun printed `ALL E2 CHECKS PASSED`. Independently: the conductor and the
    signs of `E′`, the isomorphism of 27a3 with `y² = x³ + 16`, the twist match among the 7 newforms of `S₄(144)`,
    sign `−1`, `L(g, 2) = 0` and `L′(g, 2)`.
  - **Verdict on §4.**
    - Axes 1 and 3: nothing new. The value is `L(g, 2)·L(E′, 1)³ = 0`, which degree 1 already sees, and the order is 1.
    - Axis 2: degree 3 is the first Siegel degree that builds `Ind(ψ³χ′)` from weight-2 forms alone, without a
      Kuga–Sato variety. This qualifies item 2 of §4.
    - Garrett's integral at level one cannot reach a central value, since every balanced triple of level one has
      sign `−1` (`GARRETT-PULLBACK-NOTE`). E2 needs level 432 and an incoherent section.
- **E1 (done; scripts `scripts/numerics/bocherer389/`, about 60 s, 20,710 exact checks; STRUCTURES 1.304).**
  - **Answer: no.** The vanishing at 389 has no lattice explanation like the Klein isometry at 37.
  - **Calibration.** The script reproduces the corpus exactly:
    - the Gram matrices, orbital sums and genus-character sums at 37 (`2` and `3/2`);
    - 37b1's `grossM`;
    - the class orders and the Brandt matrices `B(2)` at 37, 43, 53 and 61;
    - `kleinIso37`.
  - **Level 389.**
    - There are `h = 33` left ideal classes, with mass `97/3`: 32 classes with `w = 1` and one with `w = 3`.
    - `B(2)` matches `T₂` on `S₂(389)`: newform orbits of dimension 1, 2, 3, 6 and 20, plus the Eisenstein factor.
    - The 389a1 eigenvector satisfies `B(ℓ)φ = a_ℓφ` for `ℓ ≤ 13`, and its theta identity holds up to `q¹⁵⁰`.
    - The orbits of dimension 2, 3 and 6 have sign `−1`. The 20-dimensional orbit has sign `+1` and `L(f, 1) ≠ 0`.
  - **The test.**
    - Partition the 33 lattices of a row by isometry of `(Λ², Pfaffian)`. The classes are exactly the 22 `w`-orbits, the
      same as by `Λ²` alone or by the quaternary form, and this holds in every row.
    - The 389a1 vector sums to `±2` on 14 of the 22 types, so no isometry cancels it.
    - Over all 1,089 lattices there are 253 types, and the bilinear sum is non-zero on 105 of them.
    - Isometries are explicit and checked exactly. Non-isometry is certified by distinct orbital-count functions.
    - Positive control: the sign-`−1` vectors do cancel on every type.
  - **What causes the vanishing instead.**
    - For every pair `(i, j)` and `|D| ≤ 2000` (`|D| ≤ 1000` at 37, 43, 53 and 61),
      `S_ij(D) = ε·Σ_{g² | D} σ₁(g)·Q_ij(|D|/g²)`.
    - `Q_ij` counts pairs of elements of Gross's ternary lattices `S_i`, `S_j` with equal norm and coprime contents.
      `ε = 1/2`, or `1` when `p | D`.
    - At fundamental `D` prime to `p` this reads `S_ij(D) = ½·R_i(|D|)·R_j(|D|)`.
    - The mechanism is exact for all 561 pairs at 389. The map `x ∧ y ↦ ((xȳ − yx̄)/n, (x̄y − ȳx)/n)` embeds
      `Λ²(I_i⁻¹I_j)` in `S_i ⊕ S_j` with index `2p`. Under it, `W = (N + N′)/2` and `N − N′ = 4p·pf`.
    - So the genus-2 sums inherit their vanishing from Gross's ternary form `Σ (φ_i/w_i)·θ_{S_i}`. For 389a1 it is `0`
      up to `q²⁰⁰⁰`, past the Sturm bound: a relation in which 7 ternary theta series sum to 7 others, among 14
      pairwise non-isometric lattices. For the 20-dimensional orbit it is non-zero.
  - **Proved and observed.**
    - Exact in range: the class, Brandt, sign and `L(f, 1)` data, the partition and the vanishing.
    - The factorisation for every `D` is observed, not proved.
  - **Verdict on §4.** Item 1 is sharpened. The genus-2 sums are products of two weight-`3/2` coefficients, so they see
    `L(f, 1)·L(f ⊗ χ_D, 1)` and nothing of higher order. At sign `−1` the ternary form cancels by symmetry. At 389 it
    vanishes by arithmetic.
  - **In Lean (1.305).** The factorisation is proved for every `D` at 37, 43, 53 and 61 (`TernarySplit/`). At 389 the vanishing of every genus-2 sum is proved through Gross's ternary relation (1.306), and the split holds at every prime (1.307). The quaternion side of 389a1 is now proved as well (1.309): the 33 orders, the Brandt matrices, and Eichler's theta identity with the newform.
  - **Reviewer's checks.** The rerun from the repository printed `ALL E1 CHECKS PASSED`. Independently (PARI): the
    `T₂` factors at 389, 389a1's sign and analytic rank and `a_p` for `p ≤ 13`, and `h = 33` by Eichler's formula.
