# Construction sheet: `Ш(11a1)[3] = 0`

8 Dec 2026, lane E, round 10, item 3. Cross-check for the Kolyvagin route of S79. Numbers from PARI
(`scripts/numerics/sha3_11.py`, `sha3_11b.py`, `sha3_11c.py`), used as calibration only.

## Objects

- `E = 11a1 : y² + y = x³ − x² − 10x − 20`, `Δ = −11⁵`, `c₄ = 496`, `c₆ = 20008`, `E(ℚ) ≅ ℤ/5`.
- `ψ₃ = 3x⁴ − 4x³ − 60x² − 237x − 21` (`b₂, b₄, b₆, b₈ = −4, −20, −79, −21`). With `X = 3x`:
  `f = X⁴ − 4X³ − 180X² − 2133X − 567`, `disc f = −3⁹·11¹⁰`.
- `L = ℚ(x(P)) = ℚ[x]/ψ₃`. Its polredabs form is `x⁴ − x³ + 3x² + x − 1`, with `d_L = −3³·11²` and
  signature `(2, 1)`. It has `h_L = 1` (bnfcertify), unit rank 2, `μ_L = ±1` and Minkowski bound
  `6.82`.
- `K = ℚ(P) = L(√(4x³ − 4x² − 40x − 79))`. Its polredabs form is
  `x⁸ − 4x⁷ + 7x⁶ − 7x⁵ + 7x⁴ − 7x³ + 2x² + x − 1`, with `d_K = −3⁷·11⁴` and signature `(2, 3)`.
  It has `h_K = 1` (certified), unit rank 4, `μ_K = ±1` and Minkowski bound `28.07`.
- `K' = L(√(−3(4x³ − 4x² − 40x − 79)))`, polredabs `x⁸ − x⁷ + x⁶ − 2x⁵ − x⁴ − 2x³ + x² − x + 1`.
  It has the same discriminant `−3⁷·11⁴`, `h = 1`, unit rank 4 and `μ = ±1`.
- Splitting, as `(e, f)`:

  | prime | `L` | `K` | `K'` |
  |---|---|---|---|
  | 2 | `(1,4)` | `(1,8)` | `(1,8)` |
  | 3 | `(1,1)(3,1)` | `(2,1)(3,2)` | `(6,1)(1,2)` |
  | 5 | `(1,4)` | `(1,8)` | `(1,8)` |
  | 11 | `(1,1)(3,1)` | `(3,1)(3,1)(1,2)` | `(1,1)(1,1)(3,2)` |

## The mod-3 image: all of `GL₂(𝔽₃)`

- `ψ₃` is irreducible over `ℚ` with Galois group `S₄ ≅ PGL₂(𝔽₃)`. Modulo 2 it is `x⁴ + x + 1`,
  which is irreducible. Modulo 5, 17 and 23 it is irreducible. Modulo 7 and 13 it splits as
  `1 + 3`, and modulo 19 as `2 + 2`.
- `det ρ̄₃` is the mod-3 cyclotomic character, so it is onto `𝔽₃^×`. `GL₂(𝔽₃) → PGL₂(𝔽₃)` does not
  split, so an image whose projective image is all of `PGL₂(𝔽₃)` is all of `GL₂(𝔽₃)`, of order 48.
- Frobenius data: `char(Frob_p) ≡ x² − a_p x + p (mod 3)`.

  | `p` | 2 | 5 | 7 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 | 47 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | `a_p` | −2 | 1 | −2 | 4 | −2 | 0 | −1 | 0 | 7 | 3 | −8 | −6 | 8 |
  | `(tr, det) mod 3` | (1,2) | (1,2) | (1,1) | (1,1) | (1,2) | (0,1) | (2,2) | (0,2) | (1,1) | (0,1) | (1,2) | (0,1) | (2,2) |

  - `(1, 2)` and `(2, 2)` give `x² ± x − 1`, which is irreducible. These are elements of order 8.
  - `(0, 1)` gives `x² + 1`, of order 4.
  - `(0, 2)` gives `x² − 1`, of order 2 with `det = −1`.
  - `(1, 1)` gives `(x + 1)²`, which is `−1` times a unipotent element.

  For `p < 200` all six `(tr, det)` types occur. The counts are `(0,2)` 11, `(1,1)` 9, `(2,2)` 7,
  `(2,1)` 7, `(1,2)` 5 and `(0,1)` 5.
- `E(L)` has torsion `ℤ/5`, and `ord_{s=1} L(E/L, s) = 1` (PARI `lfunorderzero`). So `E(L)` very
  likely has rank 1, the point coming from the 3-dimensional constituent of `Ind_L^ℚ 1`.

## Local conditions for `Sel₃(E/ℚ)`

- At 11, the reduction is split multiplicative with `c₁₁ = 5` (`tamagawaNumberAt_E11Q_placeEleven`).
  Also `E₀/E₁ ≅ 𝔽₁₁^×`, of order 10, and `E₁` is pro-11. On the Tate curve, `μ₃(ℚ₁₁) = 1` and
  `3 ∤ v(q) = 5`. So `E(ℚ₁₁)[3] = 0`, hence `E(ℚ₁₁)/3 = 0`: the local condition at 11 is zero.
- At 3, the reduction is good and ordinary, with `a₃ = −1` and `#Ẽ(𝔽₃) = 5`. Since `e = 1 < p − 1`,
  torsion injects into `Ẽ(𝔽₃)`, so `E(ℚ₃)[3] = 0` and `#E(ℚ₃)/3 = 3`. The local condition is a line
  in `H¹(ℚ₃, E[3])`, which has order 9.
- At `∞`, `H¹(ℝ, E[3]) = 0`, since 3 is odd.
- For `ℓ ∉ {3, 11}` the condition is unramified.
- Greenberg–Wiles gives the ratio 1 here, so it bounds nothing: `E[3]` is self-dual, the factor
  at 3 is 3 and the factor at `ℝ` is `1/3`.

## Routes

**(a) Full 3-descent over `ℚ` (Schaefer–Stoll).** The eight nonzero points of `E[3]` form one
Galois orbit, so the étale algebra is `A = K`. `Sel₃ ↪ K(S, 3)` with `S = {3, 11}`, and with
`h_K = 1` that group has dimension 9: unit rank 4 plus 5 primes over `{3, 11}`. The norm to `ℚ`
cuts it to at most 7. The local conditions at the two primes of `K` over 3 and the three over 11
must then cut 7 down to 0.
- Needs: a certified unit group of `K` (rank 4) and local cube tests in `K_v^×/K_v^{×3}` at five
  places.
- Needs: the Schaefer–Stoll identification of `H¹(ℚ, E[3])` inside `A^×/A^{×3}`, which is not in
  TauCeti.

**(b) Restriction to `L` and a 3-isogeny descent.** `[L : ℚ] = 4` is prime to 3, so `res` is
injective on `Ш[3]`, and over `L` the line `C = {0, ±P}` is the kernel of `φ : E → E'`.
- `E[φ] ≅ ℤ/3(χ)` and `E'[φ̂] ≅ μ₃ ⊗ χ`, where `χ` is the character of `K/L`. So the two Kummer
  groups live in `K'` and in `K` (norm-one parts). Both are octic with `h = 1` and unit rank 4.
- Route (b) also needs `Sel₃(E/L) = E(L)/3`. Since `E(L)` has analytic rank 1, this needs a point
  of infinite order on `E(L)` and `Ш(E/L)[3] = 0`, which is a stronger statement than the target.
  The finish is then `cores ∘ res = 4`: `cores(E(L)/3) ⊆ E(ℚ)/3 = 0`.
- So (b) is not cheaper than (a). It trades the Schaefer–Stoll algebra for Vélu over `L` (TauCeti
  has it) and adds a rank-1 Mordell–Weil computation over `L`.

**(c) Strict/relaxed at 3, as in S56 (`Sha27ThreeSelmerBound`).** Let `Sel_str` be the classes
trivial at 3 and 11 and unramified elsewhere.
- TauCeti's orthogonality bound gives `#Sel_rel ≤ 3·#Sel_str`.
- In route (a)'s algebra, `Sel_str ⊆ O_K^×/3` with local cube conditions at the five places over
  `{3, 11}`. That is a unit computation with no `S`-units.
- `Sel₃ ⊆ Sel_rel`, and one local test at 3 removes the last line.
- This is the cheapest number-field route, but it still needs a certified unit group of the octic
  `K`.

**(d) Kolyvagin at `p = 3` (S79, now in scope).** Two inputs are proved here: `ρ̄₃` is irreducible,
and the image is `GL₂(𝔽₃)`. Irreducibility plus the transvection from the Tate curve at 11
(`3 ∤ v₁₁(Δ) = 5`) gives `SL₂(𝔽₃) ⊆ image` for `p = 3` as well. With `y_K ∉ 3E(K)` for
`K = ℚ(√−7)`, S79's K1 gives `Ш(E/K)[3] = 0`, and hence `Ш(E/ℚ)[3] = 0`. This route needs no
octic field. This sheet stays as the cross-check.

## Proved (`tau-track/TauTrack/Szpiro/ShaThree11.lean`, standard axioms)

- `eval_Ψ₃_E11Q`: `ψ₃(x) = 3x⁴ − 4x³ − 60x² − 237x − 21`.
- `psi3_ne_zero`: no rational root. `X = 3x` would be an integer root of the monic `f`, and `f` is
  odd at every integer.
- `xCoord_notMem_range_of_three_nsmul_eq_zero`: over every field `K ⊇ ℚ`, a nonzero 3-torsion
  point has an irrational abscissa. So no Galois-stable line exists: `ρ̄₃` is irreducible and there
  is no rational 3-isogeny. It follows that `[ℚ(x(P)) : ℚ] ∈ {2, 4}`, which is prime to 3, as route
  (b) needs. PARI says it is 4.
- `torsionBy_three_E11Q`: `E(ℚ)[3] = 0`.

## Where the local statements stop

`E(ℚ₃)[3] = 0` and `E(ℚ₁₁)[3] = 0` are not yet theorems. The tools exist in TauCeti's
`Affine/Point/TorsionReduction.lean`:
- `injOn_reductionHom_torsion` at 3, valid since `3 ∉ 𝔭₃²`;
- `torsionNonsingularReductionAddEquiv` at 11.

Both are stated for `W` over the fraction field of a Dedekind domain `A` at `u : HeightOneSpectrum A`.
To apply them to `E(ℚ_v)`, take `A = 𝒪[ℚ_v]`, `F = ℚ_v`, and `u` the maximal ideal. That needs:
- `IsFractionRing 𝒪[ℚ_v] ℚ_v` and the `HeightOneSpectrum` of the DVR;
- agreement of `u.valuation ℚ_v` with `Valued.v`;
- the `IsIntegral` instance;
- a transport of the residue field to `ZMod v` for the point counts `#Ẽ(𝔽₃) = 5` and
  `#Ẽ_ns(𝔽₁₁) = 10`.

The `Shapiro`/`Hilbert 90` identification of `H¹(L, μ₃ ⊗ χ)` with the norm-one part of
`K^×/K^{×3}` is not in TauCeti either.
