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
  - Feasible script-first: the maximal orders of the quaternion algebra ramified at 389 have 33 classes.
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
- **E1, E2.** Running; reported here when done.
