# S75: zeta, positivity and Tate, consolidated

ROADMAP row S75. Input: `docs/GEMINI-ZETA-TATE-NOTE-2026-12-06.md` (the note), a suggestion list from a partial read
of the repository by another AI model. §0–§2 record what the files say about each claim of the note; the rest is the
work, all on 6 Dec 2026, in `tau-track/TauTrack/S75/` and `Hub/`, with standard axioms throughout.

- **T1–T4** (§3–§6, §9). The arithmetic zeta function from Witt vectors of point counts; local Weil RH for every
  `λᵏ(n·H¹)`; one parameterised Tate pole; the ℓ-adic realisation of `NS(E_i × E_i)`, so the class-level Galois step
  is a theorem (§6.4); singular fibres and `LG(N, 2N)` over every finite field (§9).
- **T5, Weil's explicit formula** (§7). Unconditional, for `ζ`, `ζ_K`, primitive Dirichlet `L`-functions, class group
  characters and primitive ray class characters, in two forms: route B′ from TauCeti's Riesz formula (§7.5), and
  PaperLib's shape (§7.6–§7.10). Positivity in each case from the matching Riemann hypothesis, taken as a hypothesis
  only; Alpöge's proof is kept out of the chain at the owner's request. The table at the head of §7 lists the theorems.
- **Ramified Hecke characters** (§7.10). The functional equation built ourselves from Hecke's theta inversion, at
  the owner's request, and checked against Mathlib's Dirichlet root number at `K = ℚ`.
- **Link-ups** (§7.11 on). The Tate part of S62's central object `L(H²(E_i × E_i)/ℚ(i))` in Weil's explicit
  formula, with Tate's multiplicity `rank NS = 4` as the coefficient of the polar term (§7.11). The Dirichlet, class
  group and ray class formulas as one formula; S42's Epstein class `L`-functions; Kuroda at the prime sides; the
  zeros of `ξ_{ℚ(ζ₁₂)}` as those of `ξ` and three Dirichlet `ξ(χ)` (§7.12). Hecke's theta inversion for an
  imaginary quadratic field as the Weil `S` of the lattice `√2 · 𝓞_K` (§7.13). Hodge = Tate for `E_i × E_i` over
  `ℚ(i)`, and S43's four curves read `ℓ`-adically, three over `ℚ` and one over `ℚ(i)` (§6.5). S51's ladder
  `ρ = 2 + rank Hom` in every characteristic for `E_i × E_ρ` (§6.6) and over a field `F` for `E_i × E_i`,
  `ρ_F = 2 + rank End_F` read `ℓ`-adically (§6.7). S48's glue group of `E_i × E_{Ni}` as S76's braiding
  `⟨2N⟩ ⊕ ⟨2N⟩` (§6.8). S44's Weil-type curves `y² = x·h(x²)` with `E_i` as the genus-one member (§6.9).
- **Consolidation** (§7.14). S42's Epstein completion of a class group `L`-function and §7.9's `ξ_χ` are one
  function, and their two functional equations are one: `W(χ) ξ_{χ⁻¹} = ξ_χ` for imaginary quadratic fields.
- **R2, the level-`2` newform `f₂`** (§10, 7 Dec 2026).
  - Weil's explicit formula for `L(f₂, s)`, with `L(f₂, 5) > 0`.
  - The root number `χ_D(−2)` of every odd quadratic twist, from Atkin–Li's matrix. It joins the empty class
    `t ≡ 7 (mod 8)` of the Shimura rays to vanishing central values.
  - Each ray as the quotient `L(f₂, s)/L(s − 4, χ_{−t})`, with its explicit formula.
- **Open** (§8): proposals awaiting the owner's choice.

## 0. How the claims were checked (6 Dec 2026)

- Our corpus first: `ls TauTrack/{Hub,CauchyDirichlet,S54,S56,S62,S73,Zeta12,LambdaRing,S55}`; every file the note
  names exists (36 files, line counts taken). Grep over `tau-track/TauTrack`, `docs`, `scripts` for each constant the
  note names.
- Libraries: `octo` over Mathlib/core/batteries (`v4.37.0-rc1` databases; no local database is installed and TauCeti
  has no octo corpus), then grep of the exact terms in TauCeti (`.lake/packages/TauCeti`, pin `main-2026-12-01`) and
  Mathlib. Queries: "Hasse–Weil zeta function of an elliptic curve over a number field", "zeta function of a scheme
  of finite type over the integers as Euler product over closed points", "number of points of projective space over
  a finite field", "local polynomial of an elliptic curve with multiplicative reduction". Grep terms:
  `hasseWeil`, `HasseWeilZeta`, `arithmeticZeta`, `schemeZeta`, `dedekindZetaCoeff`, `zetaFunction`,
  `localPolynomial`, `HasMultiplicativeReduction`, `TateModule`.
- PaperLib (DeepMind formal-papers, AI-generated): `gh search code` for `zetaFunction`, `Hasse-Weil`, `HasseWeil`,
  `hasseWeilZeta` (the API rate limit stopped further searches).

## 1. The note's baseline table (§1), checked

| Claim | Verdict | Evidence |
|---|---|---|
| Bell series, `multiplicativeSubmonoid`, `multiplicativeEquiv` | true | `CauchyDirichlet/Bell.lean:217, 235` |
| `BigWittVector` ↔ series with constant term 1 | true | `S73/LambdaWitt.lean:101` (`oneSeriesEquiv`), `CauchyDirichlet/Witt.lean` (`wittSeries_add`, `theta_wittSeries`) |
| Λ-characters, `ε(λ_{−X}(z))` | true | `S73/EulerHopf.lean`, `S73/LambdaH2.lean:115` (`eulerFactor`) |
| Pencil positivity ⟺ roots on `|α|² = q` | true | `Hub/RHPencil.lean:98` (`rh_iff_pencil_nonneg`), `:211` (`frobenius_rh`) |
| Local RH for `η(4z)²η(8z)²`, `η(3z)²η(9z)²` | true | `S62/WeilFrobenius.lean:152, 160` (`localRH_eta32`, `localRH_eta27`) |
| PSD kernels `heckeKernel_one`, `heatPl`, `garrettCusp` | name slip | the first is `petersson_heckeKernel_one` (`S62/LagrangianPetersson.lean:170`); `heatPl` `S62/HeatPositivity.lean:105`; `garrettCusp` `S62/GarrettPullback.lean:212` |
| Finite-field `Z(E/𝔽_q, T)` in TauCeti | true | TauCeti `AlgebraicGeometry/EllipticCurve/Isogeny/Frobenius/Zeta.lean:153` (`zetaFunction`), `:220` (`zetaFunction_eq_mul_inv`) |
| Full modularity of `27a3` | true | `S56/BSD27Two.lean:32` (`modularity_27a3`) |
| Prime-level modularity of `32a` | true | `S56/EulerCoeff.lean:157` (`LFunction_E32Q_prime_eq_coeff`); no all-`n` statement anywhere |
| `L(H²(E_i × E_i), s)` glued and continued | true | `S62/H2Package.lean:370` (`LSeries_h2Fun`), `S62/TatePole.lean:192` |
| Non-CM modularity as a named structure field | true | `S48/BSD11.lean:117` (`modularity : ∀ n, E11Q.LFunction n = newform11 n`) |
| Pole orders 3 and 4 for `E_i × E_i`, `E_ρ × E_ρ` | true | `S62/TatePole.lean:201, 218`; `Zeta12/TatePoleRho.lean:188, 212` |
| Frobenius on `NS` modelled | true | `S62/GaloisTate.lean:130` (`frobClass`), `Zeta12/GaloisRho.lean:253` (`frobClassRho`) |
| `TauCeti.dedekindZetaCoeff K` | true | TauCeti `NumberTheory/ArithmeticDirichletSeries/Trivial.lean:56` |
| Curve names | note | `E11Q` is `y² + y = x³ − x² − 10x − 20`: Cremona 11a1, LMFDB 11.a2, TauCeti's `curve11a2`. The note uses both labels for the one curve. |

## 2. The note's gap audit (§4), checked

| Gap (as the note gives it) | Verdict | Evidence |
|---|---|---|
| No arithmetic zeta for schemes | true in our corpus, Mathlib, TauCeti | no hit for the grep terms above. **PaperLib has a local one**: `PaperLib/NumberTheory/ArithmeticGeometry/HasseWeilZeta.lean`, `Scheme.Hom.hasseWeilZeta (a : X ⟶ Spec F) : ℚ⟦X⟧` over a finite field, with Dwork rationality claimed unconditional and `hasseWeilZeta_projectiveSpace` (`PaperLib/AlgebraicGeometry/PerverseSheaves/GrothendieckLefschetz.lean:96, 470`); the trace formula there is a `@[megatheorem_corollary]`. Not a dependency of tau-track; not imported. |
| No full Hasse–Weil `ζ(E, s)` | true | Mathlib has `WeierstrassCurve.LFunction`; TauCeti has `zetaFunction` over finite fields only. `docs/ROADMAP.md` S35 states `ζ(s)ζ(s − 1)/L(E, s)` in prose. |
| `32a` modularity stops at primes | true | see §1; every ingredient is proved (`S56/RungMultiplicative.lean:415`, `S56/RungEuler.lean:408–427`, `S56/Ladder32.lean:95`, `S56/EulerCoeff.lean:135–160`) |
| `E_ρ × E_ρ` skips the all-`n` gluing | true | `Zeta12/TatePoleRho.lean:34–36` and `:173–176`: "the Dirichlet-series identity over all `n` is not restated here"; `LH2Rho` is *defined* as the product |
| `11a2` misses its bad factor at 11 | true | `S56/EulerCoeff.lean:24–25`, `S56/EulerCoeffCurve.lean:36–37`: "multiplicative reduction is not treated". TauCeti now has the bad factor in general: `localPolynomial_eq_of_not_hasGoodReduction` (`AlgebraicGeometry/EllipticCurve/LocalPolynomial.lean:205`), `1 − a T` with `a` the trace of the reduction. |
| No étale cohomology or cycle class map | true (wall W6) | `docs/PAPERLIB-SCAN-2026-12-05.md` §2 |
| Frobenius on `NS` modelled | true | §1 |
| Local RH does not give global RH | true | — |
| General modularity absent | true | — |
| Epstein ≠ Euler product off `h = 1` | true as a statement of scope | — |
| Duplicates (`ramanujan_iff_local_rh` / `saitoKurokawa_rh_cusp`, `cohen_bell` / `bell_cohenAF`, five models of `ℤ[ρ]`) | true, already recorded | `docs/REVIEW-2026-12-04.md:121–140`; `Hub/RamanujanEuler.lean:59, 93`, `Hub/SpinorFactor.lean:110`, `Hub/ConductorTower.lean:111` |
| F7 (`tate_EiEi_rat` docstring) | true, open | `docs/REVIEW-2026-12-04.md:188`, `docs/REVIEW-2026-12-02.md:212`; `S62/GaloisTate.lean:273` |
| `S62/LagrangianPoints.lean` has `ζ_{LG} = ∏ ζ(s − ΣS)` in prose only | true | `S62/LagrangianPoints.lean:19–28`; the count `natCard_lagrangianSub_eq_sum` is proved over `𝔽_p` only, not `𝔽_{pⁿ}` |

No claim of the note was found false. Two were imprecise: a constant name (`heckeKernel_one`) and the curve label.

## 3. T2: the three loose ends (done)

| Item | Result | File, commit |
|---|---|---|
| `32a` modularity at every `n` | `modularity_32a (n) : E32Q.LFunction n = coeff n eta32Series`. Both sides are multiplicative (`E32Q.isMultiplicative_LFunction`; `eta32AF_isMultiplicative` from `hecke32_mul`), and at prime powers both satisfy the same Hecke recursion (`hecke32_prime_pow` against S56's prime-level `LFunction_E32Q_prime_eq_coeff`). | `S56/Modularity32All.lean`, c250b2e |
| The bad factor at `11` | `WeierstrassCurve.LFunction_baseChange_prime_pow_of_dvd`: for an integral model with `p ∣ Δ`, `p¹² ∤ Δ`, `a(pᵉ) = a_pᵉ` with `a_p` TauCeti's `frobeniusTrace` of the reduction (from TauCeti's `localPolynomial_eq_of_not_hasGoodReduction`). Instance `LFunction_E11Q_eleven_pow : E11Q.LFunction (11ᵉ) = 1`: split multiplicative reduction, Euler factor `1/(1 − 11^{−s})` (`card_curve11a2_eleven`, `frobeniusTrace_curve11a2_eleven`). | `S56/EulerCoeffBad.lean`, c250b2e (docstring 5a803eb) |
| `L(H²(E_ρ × E_ρ), s)` glued at every `n` | `h2FunRho := idA³ ⋆ χ₋₃·id ⋆ c_ρ` with its Euler factors (`bell_h2FunRho_mul_h2CharPoly` at `p ≠ 3`, `bell_h2FunRho_three`), and `LSeries_h2FunRho_eq_LH2Rho (hs : 2 < Re s) : L(h2FunRho, s) = LH2Rho s`, the continuation of `TatePoleRho.lean`. The coefficient bound `abs_cRho_le` comes from local RH through `Hub/LocalRHBound.lean`: **`abs_le_of_heckeRecur`: if `a(pᵉ)` satisfies the Hecke recursion of `1 − sX + r²X²` and `s² ≤ 4r²`, then `|a(pᵉ)| ≤ (e + 1)rᵉ`**. | `Zeta12/H2FunRho.lean`, `Hub/LocalRHBound.lean`, 5a803eb |

## 4. T1: the arithmetic zeta function from point counts (done, 6c127fd)

`Hub/ArithmeticZeta.lean`. A family of big Witt vectors `x : Nat.Primes → W(R)` defines

  `arithmeticZeta x := ∏_p (Bell series wittSeries(−x_p))`, so `bell p (arithmeticZeta x) = ∏ₙ (1 − x_{p,n} Xⁿ)⁻¹`

(`bell_arithmeticZeta`). For a scheme `X` of finite type over `ℤ`, `x_{p,n}` is the number of closed points of degree
`n` on `X_{𝔽_p}`, and the ghost components of `x_p` are the point counts `#X(𝔽_{pⁿ})`. The logarithmic derivative
reads them off: **`logDeriv_arithmeticZeta_apply`: `(ζ_{−x} ⋆ ∂_p ζ_x)(pⁿ) = w_n(x_p)`**, with S57's valuation
derivation `∂_p` (the Dirichlet form of `−d/ds` at `p`).

- General API: `arithmeticZeta_isMultiplicative`, `eq_arithmeticZeta` (a multiplicative `f` with
  `bell p f · wittSeries(x_p) = 1` for all `p` is `arithmeticZeta x`), `arithmeticZeta_add` (Witt sum ↦ Dirichlet
  product: disjoint union ↦ product of zeta functions), `arithmeticZeta_neg_mul`, `arithmeticZeta_sum`,
  `arithmeticZetaHom`, `arithmeticZeta_injective`.
- Instances, each with its ghost components:
  - `arithmeticZeta_affine j`: `𝔸ʲ` gives `n ↦ nʲ`, that is `ζ(s − j)`; `arithmeticZeta_spec_int`: `Spec ℤ` gives `ζ`.
  - `arithmeticZeta_projective n`: `ℙⁿ` gives `∏_{j ≤ n} ζ(s − j)`; `ghost_projective`, `card_projective_galoisField`
    (Mathlib's `Projectivization.card_of_finrank` over `GaloisField p m`), `logDeriv_arithmeticZeta_projective`.
  - `arithmeticZeta_lagrangian N`: `LG(N, 2N)` gives `∏_S ζ(s − Σ_{k∈S}(k + 1))`, the prose formula of
    `S62/LagrangianPoints.lean`; `ghost_lagrangian_one` matches `#LG(N, 2N)(𝔽_p)` (`Siegel.LagrangianSub`).
  - `arithmeticZeta_numberField K`: with `numberFieldWitt K p := Σ_{𝔭 ∣ p} V_{f_𝔭}[1]`, the arithmetic zeta of
    `Spec 𝓞_K` is TauCeti's Dedekind zeta coefficients `normCoeff K 1`; `ghost_numberField`:
    `w_m = Σ_{𝔭 ∣ p, f_𝔭 ∣ m} f_𝔭`, the number of `𝔽_{pᵐ}`-points of `Spec 𝓞_K`.

`Hub/HasseWeilZeta.lean`: `hasseWeilZeta E` for an integral Weierstrass model `E`, built from the model Witt
vectors `[1] + [p] − ofSeries(1 − a_pX + δ_pX²)` (`δ_p = p` at good `p`, `0` at bad `p`).

- `bell_hasseWeilZeta_mul`: `bell p ζ_E · (1 − X)(1 − pX) = 1 − a_pX + δ_pX²`; `hasseWeilZeta_mul_LFunction`
  (`p¹² ∤ Δ` for all `p`): **`ζ_E ⋆ L(E) = ζ ⋆ id`, that is `ζ(E, s) = ζ(s)ζ(s − 1)/L(E, s)`**.
- `map_bell_hasseWeilZeta`: at good `p` the Bell series is TauCeti's `zetaFunction` of the reduction.
- `logDeriv_hasseWeilZeta`: at good `p`, `(ζ_{−x} ⋆ ∂_p ζ_E)(pⁿ) = #E(𝔽_{pⁿ})` (TauCeti's `pointCount` over
  `GaloisField p n`); `logDeriv_hasseWeilZeta_one`: at every `p`, `n = 1`.
- Instances `hasseWeilZeta_curve32`, `hasseWeilZeta_curve27`, `hasseWeilZeta_curve11a2` (with T2's all-`n`
  modularity of 32a and the bad factor at 11).

Classical: Hasse and Weil (the zeta function of a curve over `𝔽_q`), Serre (*Zeta and L functions*, 1965) for the
scheme form `ζ_X(s) = ∏_{x closed} (1 − N(x)^{−s})⁻¹`; the Witt-vector reading of the point counts is the classical
correspondence between `Λ`-rings and zeta functions (Grothendieck, Ramachandran). The two remainders (bad `p` with
`n > 1`; the Lagrangian count over `𝔽_{pⁿ}`) are done in §9.

## 5. T3: local Weil RH for every `λᵏ(n·H¹)` (done, 74f4bfa)

`Hub/LambdaPurity.lean`, on TauCeti's line-monomial `λ`-ring `ℤ[ℂ^×]` (S73's `LambdaH2.lean`).

- `IsPure q w z`: every Frobenius eigenvalue `γ` in `z` has `|γ|² = q^w`. Closed under `+`, `·`, sums, `n•`
  (`IsPure.add`, `.mul`, `.sum`, `.nsmul`), and **`IsPure.lambda`: if `z` is pure of weight `w`, then `λᵏ z` is pure
  of weight `kw`** (by induction on `z`, `PreLambdaStructure.lambda_add` and `lineMonomial_lambda_single`).
- `isPure_lambda_hodge`, `isPure_H2`; `isPure_lambda_hodge_iff` (`0 < k ≤ n`): `λᵏ(n·([α] + [β]))` is pure of weight
  `k` exactly when `|α|² = |β|² = q`.
- `IsEffective`, `rootMultiset`, `eulerFactor_eq_prod`: an effective class has Euler factor `∏ (1 − γX)` over its
  roots; `pencil_lambda_hodge`: the pencil form of `RHPencil.lean` is nonnegative on `λᵏ(n·H¹)`.
- **`weil_rh_power_elliptic`: for an elliptic curve `W` over `𝔽_q` with Frobenius root `α`, `λᵏ(n·([α] + [ā]))` is
  pure of weight `k`**: Weil's RH for `E` (`frobenius_rh`) passes to `λᵏ(n·H¹(E)) = Hᵏ(Eⁿ)` (Künneth) for every
  `n` and `k`.

Classical: Weil (1948) for curves and abelian varieties; that purity is stable under `⊗` and `λᵏ` is the formal
part of Deligne's weight formalism. Standard axioms throughout.

## 6. T4: the Tate strand, parameterised (done, aa8424d; `E_ρ` and the docs 7bf4ee2)

### 6.1 One pole theorem

`S62/TatePole.lean`, section "The Tate pole, parameterised":

- `hasPoleOfOrder_zeta_sub_pow_mul`: `ζ(s − w)ᵃ G(s)` has a pole of order exactly `a` at `s = w + 1` when `G` is
  continuous and nonzero there (any `w ∈ ℂ`; S51's edge lemma at `w = 2` is this case).
- `hasPoleOfOrder_zeta_sub_pow_mul_LFunction`: the same with `L(χ, s − w)ᵇ` for any nontrivial Dirichlet character
  (`L(χ, 1) ≠ 0`, Dirichlet; Mathlib's `LFunction_apply_one_ne_zero`).
- `hasPoleOfOrder_tateShape`: **if `χ ≠ 1` and the cusp form `f` is positive on the imaginary axis, then
  `ζ(s − w)ᵃ L(χ, s − w)ᵇ L(f, s)ᶜ` has a pole of order exactly `a` at `s = w + 1`, for every real `w > −1`**.
- `hasPoleOfOrder_cmH2`: the case `w = 1` (pole at `s = 2`), the note's suggested statement.

Instances, with the old names and statements unchanged:

| Theorem | `χ` | `f` | `(a, b, c)` |
|---|---|---|---|
| `hasPoleOfOrder_LH2` | `χ₋₄` | `η(4z)⁶` | `(3, 1, 1)` |
| `tate_shape_gauss` | `χ₋₄` | `η(4z)⁶` | `(4, 4, 2)` |
| `hasPoleOfOrder_LH2Rho` | `χ₋₃` | `η(3z)²η(9z)²Θ_{A₂}(3z)` | `(3, 1, 1)` |
| `tate_shape_eisenstein` | `χ₋₃` | `η(3z)²η(9z)²Θ_{A₂}(3z)` | `(4, 4, 2)` |

The four proofs shrink to one call each. Dependents rebuilt: the 39 modules downstream of `S62/TatePole`,
`S62/GaloisTate` and `Zeta12/TatePoleRho` (leaves `Hub/LambdaPurity`, `Hub/SiegelS62Bridge`, `S62/GaloisFrobenius`,
`S62/HeckeKernelTwelve`, `S65/PluckerRankTwo`, `S65/SiegelEisensteinCoeff`, `S73/GenusTwoSplit`, `S73/HalfSpin`,
`Zeta12/H2FunRho`, `Zeta12/Table`).

### 6.2 F7

The docstrings of `tate_EiEi_rat` and `tate_EiEi_gauss` (`S62/GaloisTate.lean`) now say "(modelled action)" and point
to §6.3. `docs/REVIEW-2026-12-04.md` is left as written (a dated review); this account records the fix. Since §6.5 the
modelled invariants are proved equal to the genuine `ℓ`-adic ones, so both statements hold with the genuine action.

### 6.3 The probe: can TauCeti's `T_ℓ` API replace `frobClass`?

**Answer: not at the level of classes; yes at the level of the sign.**

What TauCeti has (pin `main-2026-12-01`, listed 6 Dec 2026):

- `tateModuleGaloisRepresentation` (`TateModule/Galois.lean:80`), `det_tateModuleGaloisRepresentation`
  (`TateModule/Determinant.lean:52`); `pointGaloisAction`, `torsionGaloisAction` (`Affine/Point/Galois.lean:62, 78`).
- `Isogeny.galoisConj` (`Isogeny/Galois.lean:116`) and `galoisAction` (`:265`); `Isogeny.Hom.map`
  (`Hom/BaseChange.lean:65`), `Hom.mapRingHom` (`Hom/Ring.lean:256`).
- `WeierstrassCurve.gaussianIntCMAction` (`Hom/ComplexMultiplication.lean:302`), `CMAction.map` (`:187`),
  `CMAction.surjective_of_finrank_le` (`:213`), `GeometricEnd` (`Hom/Geometric.lean:30`); `AutCoeff`
  (`Twist/Cocycle.lean:55`), `autGroupMulEquiv` (`Aut.lean:305`, needs `j ≠ 1728`).
- `TauCeti.CurveX3SubX.curve` (`EC/CurveX3SubX.lean:41`): coefficients, `Δ`, 2-torsion; no CM map.
- `NumberField.isArithFrobAt_apply_sqrt` (`NumberField/Frobenius.lean:156`), `exists_isArithFrobAt_int_of_liesOver`
  (`:82`).

What it lacked (morning of 6 Dec): a map `End(E) → End(T_ℓ E)`, the Galois action on `End(E_{ℚ̄})` as a ring with
`End(E_{ℚ̄}) ≅ ℤ[i]` in characteristic 0, and the cycle class map (`NS → H²_ét`). "No CM structure on `y² = x³ − x`"
was a misreading: `gaussianIntCMAction` applies to any short normal form with `a₆ = 0`, so to `CurveX3SubX.curve` once
its `IsShortNF` instance is registered. The afternoon's §6.4 builds the first two; W6 has fallen for `E_i × E_i`.

What was built instead, `S62/GaloisFrobenius.lean`:

- `isArithFrobAt_apply_sqrt_neg_one`: **for an arithmetic Frobenius `σ ∈ Gal(K/ℚ)` at a prime above an odd `p` and
  `ι² = −1`, `σ(ι) = χ₋₄(p)·ι`** (TauCeti's `isArithFrobAt_apply_sqrt`, Mathlib's `legendreSym.at_neg_one`).
- `isArithFrobAt_cmMap`: `σ([ι]P) = [χ₋₄(p)·ι](σP)` on `K`-points: `σ` maps the graph of `[ι]` to the graph of
  `[σ(ι)]`.
- `autClass σ ι` and **`frobClass_eq_autClass`: `frobClass p = autClass σ ι`**: the modelled rule is the action of
  any genuine Frobenius element on `√−1`.
- `galoisInvFrob K ι`, `galoisInvFrob_eq` (`K/ℚ` Galois): the classes fixed by all genuine Frobenius elements at odd
  primes are `galoisInv oddPrimes`; `finrank_galoisInvFrob = 3`.
- **`tate_EiEi_rat_frob`: the pole order of `L(H²(E_i × E_i), s)` at `s = 2` is the rank of the classes fixed by the
  arithmetic Frobenius elements of `Gal(K/ℚ)`**, for any Galois `K ∋ √−1`; `tate_EiEi_rat_cyclotomic` is
  `K = ℚ(ζ₄)`.

The same for `E_ρ × E_ρ`, `Zeta12/GaloisFrobeniusRho.lean`, through roots of unity rather than square roots, so that
`p = 2` is covered:

- `isArithFrobAt_apply_cubeRoot`: **`σ(ρ) = ρ^p` for `ρ³ = 1` and `p ≠ 3`** (Mathlib's
  `AlgHom.IsArithFrobAt.apply_of_pow_eq_one` on `𝓞 K`, `Int.card_ideal_quot`); `isArithFrobAt_cmRho`.
- `frobClassRho_eq_autClassRho`, `galoisInvFrobRho_eq` (`= galoisInvRho primesNotThree`), `finrank_galoisInvFrobRho`,
  **`tate_ErEr_rat_frob`**, `tate_ErEr_rat_cyclotomic` (`K = ℚ(ζ₃)`).

Still modelled, in both files: the passage from the transported cycle (`isArithFrobAt_cmMap`, `isArithFrobAt_cmRho`)
to its class (`conjClass_graphClass`, `conjRho_graphClass`), which is the Galois equivariance of the cycle class map.

### 6.4 The class-level step for `E_i × E_i`, built (a61e875)

The morning's construction sheet (objects `NS = ℤ² ⊕ End(E)` and `ℤ_ℓ² ⊕ End(T_ℓ E)`; missing (i) `T_ℓ` of an
isogeny, (ii) `[i]` on `y² = x³ − x`) is built in three files, standard axioms throughout.

- `S75/TateHom.lean`: `tateHom ℓ : Hom W₁ W₂ →+ (T_ℓ W₁ →ₗ[ℤ_ℓ] T_ℓ W₂)` (TauCeti's `TateModule.mapLinearMap` of
  `pointMapHom`), `tateHom_id`, `tateHom_comp`, the ring map `tateEnd : End(W) →+* End_{ℤ_ℓ}(T_ℓ W)`.
  **`tateHom_galois_comm`: for `h` defined over `F` and `σ ∈ Gal(K/F)`, `ρ_ℓ(σ) ∘ T_ℓ(h_K) = T_ℓ(h_K) ∘ ρ_ℓ(σ)`**
  (TauCeti's `pointMap_map_algebraMap_map`).
- `S75/GaussianCM.lean`: on `y² = x³ + a₄x` over `L ∋ ι`, `ι² = −1`, TauCeti's `gaussianIntCMAction`;
  **`pointMap_gaussianIntCMAction_sqrtd_some`: `[i](a, b) = (−a, ιb)`**; `tateGauss ι : ℤ[i] →+* End(T_ℓ)`;
  **`tate_gaussCM_galois`: `ρ_ℓ(σ) ∘ T_ℓ[α]_ι = T_ℓ[α]_{σι} ∘ ρ_ℓ(σ)`**; `tate_gaussCM_neg`:
  `T_ℓ[α]_{−ι} = T_ℓ[ᾱ]_ι`.
- `S75/EtaleRealisation.lean`: `cycleClass : NS → ℤ_ℓ² × End(T_ℓ E)`, `x ↦ (x_{E×0}, x_{0×E}, T_ℓ[classGauss x])`;
  `galClass σ ι` (the identity if `σι = ι`, `conjClass` if not); **`cycleClass_galClass`:
  `cl(σ·x) = ρ_ℓ(σ) cl(x) ρ_ℓ(σ)⁻¹`, the Galois equivariance of the cycle class map that §6.3 left modelled**;
  `tateGauss_injective` (over a separably closed field with `ℓ` invertible, by `[α][ᾱ] = N(α)`) and
  `cycleClass_injOn` (on `NS`); **`tate_EiEi_rat_etale`: over `ℚ̄ = AlgebraicClosure ℚ`, the pole order of
  `L(H²(E_i × E_i), s)` at `s = 2` equals the rank of the classes in `NS` whose `ℓ`-adic realisations are fixed by
  `Gal(ℚ̄/ℚ)`**, namely 3. (`T_ℓ` over a number field is `0`, so the realisation is taken over `ℚ̄`.)
- Not formalised: the identification of `ℤ_ℓ² ⊕ End(T_ℓ E)` with `H²_ét(E × E, ℤ_ℓ(1))` (Künneth and the Weil
  pairing, Silverman *AEC* III.8), which is classical.
- `E_ρ × E_ρ` is not built. TauCeti's `CMAction` definitions (grep of `def`/`abbrev` with `CMAction` over TauCeti,
  6 Dec 2026) are `gaussianIntCMAction`, `gaussianIntCMActionCurveX3AddX` and `CMAction.map`; a `ℤ[ρ]` action
  `(x, y) ↦ (ρx, y)` on `y² = x³ + 1` is the missing input, after which the three files carry over.

Classical: Tate modules and `End(E) ⊗ ℤ_ℓ ↪ End(T_ℓ E)` (Silverman *AEC* III.7); Deuring (CM by `ℤ[i]`); Tate
(1966) for the conjecture on `E × E` over finite fields.

### 6.5 Link C2: Hodge = Tate over `ℚ(i)`, and the four curves `ℓ`-adically (6 Dec 2026, night; 155576f)

`S75/TateGaussEtale.lean` joins §6.4 to S43's four curves, S52's Hodge classes and S62's pole over `ℚ(i)`.
- `cycleClass_fixed_of_apply_eq`: an element of `Gal(L/F)` that fixes `ι` fixes the realisation of every class. Read
  over `ℚ̄`, `Gal(ℚ̄/ℚ(i))`, the stabiliser of `ι`, fixes all of `NS`.
- `tate_EiEi_gauss_etale`: **Hodge = Tate for `E_i × E_i` over `ℚ(i)`.** The classes with `Gal(ℚ̄/ℚ(i))`-fixed
  realisation are all of `NS` (S62's `hodgeClasses hodgeI 1`). Their rank is the order of the pole of
  `L(H²/ℚ(i), s) = L(H², s) L(H² ⊗ χ₋₄, s)` at `s = 2` (S62's `tate_EiEi_gauss`, there with the modelled action). It
  equals the dimension of S52's rational Hodge classes (`finrank_rationalHodge_Ei_two_one`): `4 = 4 = 4`.
- `conjClass_classGraphI`: `Γ_{−i} = 2[E × 0] + 2[0 × E] − Γ_i`, by computation. It is the unique solution of
  `Γ_{−i} · (E × 0, 0 × E, Δ, Γ_i) = (1, 1, deg(1 + i), deg 2i) = (1, 1, 2, 4)` against S51's Gram matrix (determinant
  `−4`).
- `fourCurves_galoisAct`, `fourCurves_rat_etale`: **the four curves `ℓ`-adically.**
  - Every `σ ∈ Gal(ℚ̄/ℚ)` fixes the realisations of `E × 0`, `0 × E` and `Δ`.
  - An element moving `ι` sends the realisation of `Γ_i` to that of `Γ_{−i}`, which differs from it (injectivity of
    `cl` on `NS`).
  - So the base case reads three plus one. Three curves are defined over `ℚ` and give the pole of order 3
    (`tate_EiEi_rat_etale`). The fourth is defined over `ℚ(i)` and completes the pole of order 4 there.

- `galoisInv_oddPrimes_eq_etaleInv`, `mem_galoisInv_oddPrimes_iff_etale`, `mem_galoisInv_splitPrimes_iff_etale`:
  **S62's modelled Frobenius action has the same invariants as the genuine `ℓ`-adic action**, over `ℚ` (odd primes,
  `Gal(ℚ̄/ℚ)`) and over `ℚ(i)` (split primes, `Gal(ℚ̄/ℚ(i))`). So S62's `tate_EiEi_rat` and `tate_EiEi_gauss`, which
  F7 (§6.2) marked "(modelled action)", hold with the genuine action.

Classical: for divisors on abelian varieties over number fields, Tate's conjecture is Faltings's theorem (1983)
`[memory]`. Here it is the shape at the level of classes, with the `ℓ`-adic Galois action read off TauCeti's Tate
module.

### 6.6 Link C2: the ladder of `E_i × E_ρ` in every characteristic (6 Dec 2026, night; 1696ffb)

`S75/MixedLadder.lean` reads S67's Frobenius on `H²(E_i × E_ρ)` on S51's ladder `ρ(E × E′) = 2 + rank Hom(E, E′)`.
- `finrank_homLattice_I_rho`, `homLattice_I_rho_eq_bot`: S67's `ρ(E_i × E_ρ) = 2` (`finrank_NSiRho`) against S51's
  `finrank_hodgeClasses_prod` gives `Hom(E_i, E_ρ) = 0`. Over `ℂ` the product stands on the bottom rung.
- `rootMultiplicity_h2Mixed_off`, `rootMultiplicity_h2Mixed_eleven`: the eigenvalue `p` of `Frob_p` on `H²` has
  multiplicity `2` for `p ≢ 11 (mod 12)` and `4` for `p ≡ 11`. The eigenvalue `−p` has multiplicity `0` and `2`.
- `tateCount_off`, `tateCount_eleven`, `h2Mixed_mul_comp_neg_eleven`: over `𝔽_{p²}` the eigenvalue `p²` of `Frob_p²`
  has multiplicity `2` for `p ≢ 11` and `6` for `p ≡ 11`. At `p ≡ 11`,
  `det(1 − X·Frob) det(1 + X·Frob) = (1 − p²X²)⁶`, so every eigenvalue of `Frob²` is `p²`.
- `ladder_EiErho` puts the three counts side by side.

Reading: by Tate's theorem for abelian varieties over finite fields (1966), the multiplicity of `q` as an eigenvalue of
the `q`-Frobenius on `H²` is the Picard number over `𝔽_q`, again `2 + rank Hom_{𝔽_q}`. Off the `χ₁₂` row the ladder
stays on its bottom rung in every characteristic. On the row both reductions are supersingular with trace `0`, so over
`𝔽_p` they are isogenous and `ρ = 4`. Over `𝔽_{p²}`, `ρ = 6 = b₂`: a supersingular abelian surface (Shioda),
above S51's ceiling `ρ ≤ 4` in characteristic `0` (`finrank_hodgeClasses_prod_le`).

### 6.7 Link C2: the arithmetic ladder, `ρ_F = 2 + rank End_F` (6 Dec 2026, night; 23815e0)

`S75/ArithmeticLadder.lean` reads S51's ladder for `E_i × E_i` over a field `F`, with §6.4's `ℓ`-adic realisation.
- `endOver F ι`: `End_F(E_i)` inside `ℤ[i]`, the `α` fixed by every `σ ∈ Gal(L/F)`.
- `tateGauss_galois_iff`: **`T_ℓ[α]` commutes with the Galois action on the Tate module exactly when `α ∈ End_F`.**
  This has the shape of Tate's isogeny theorem, for the endomorphisms coming from `ℤ[i]`.
- `mem_etaleInv_iff_endOver`, `etaleInvEquiv`: the classes with Galois-fixed realisation are `ℤ² × End_F`, the two
  fibres and the endomorphisms defined over `F`. This is S51's `hodgeClassesProdEquiv` over `F`.
- `finrank_etaleInv`: **`ρ_F = 2 + rank End_F`**. `finrank_etaleInv_rungs`: `3 = 2 + 1` if some `σ` moves `√−1`, and
  `4 = 2 + 2` if none does.
- `ladder_rat_etale`: over `ℚ`, `End_ℚ = ℤ`, `ρ_ℚ = 2 + 1` is the order of the pole of `L(H², s)` at `s = 2`, and
  `T_ℓ[α]` is `Gal(ℚ̄/ℚ)`-equivariant exactly for `α ∈ ℤ`.

So over `ℚ` the CM surface `E_i × E_i` stands on the middle rung, where a curve without complex multiplication stands
over `ℂ` (S51's `finrank_hodgeClasses_three`). It reaches the top rung over `ℚ(i)`. Classical: Tate (1966) and
Faltings (1983) for `Hom_F(A, B) ⊗ ℤ_ℓ = Hom_{Gal}(T_ℓA, T_ℓB)` `[memory]`; here the part of it that `ℤ[i]` sees.

### 6.8 Link C2: S48's glue group carries S76's braiding `⟨2N⟩ ⊕ ⟨2N⟩` (6 Dec 2026, night; c1f83cd)

`S75/GlueBraiding.lean` joins S48's glue group of `E_i × E_{Ni}` (`glueEquiv`, `index_ns_sup_tr`) with S76's rank-one
braiding (`Braiding/RankOne.lean`, imported and not edited). Pairings are S43's `wedgeZ`. The intersection form is its
negative, and under it `T = ⟨2N⟩ ⊕ ⟨2N⟩` is positive definite.
- `glue_eq_wedgeZ`: **S48's glue map is the pairing with `T`**, `glue x = (⟨x, t₁⟩, ⟨x, t₂⟩) mod 2N`: the projection
  of `Λ²ℤ⁴` to the discriminant group `T^∨/T`.
- `nsProj`, `nsProj_perp`, `nsProj_halfNorm`: the `NS`-component
  `π(x) = x + (⟨x, t₁⟩/2N)t₁ + (⟨x, t₂⟩/2N)t₂` is orthogonal to `T`, and
  `π(x)²/2 = x²/2 + (⟨x, t₁⟩² + ⟨x, t₂⟩²)/4N`, with `x²/2 ∈ ℤ` (`wedgeZ_self_eq`).
- `exp_nsProj_halfNorm`: **`e(π(x)²/2) = e(μ²/4N) e(ν²/4N)` for `(μ, ν) = glue x`**. The discriminant form of `NS`,
  read through the glue, is S76's `⟨2N⟩ ⊕ ⟨2N⟩`. Under the intersection form it is the inverse of that of `T`.
- `sum_glueForm_eq`: the Gauss sum of the glue group is `((1 + i)√N)² = 2N·i = √(4N²) · e(2/8)`, central charge `2`.
- `glue_braiding_four`: at `N = 4`, S43's gap, the glue group has order `64` and Gauss sum `8i`.

Classical links reached: Nikulin (1979), `A_NS ≅ A_T` with `q_NS = −q_T` for a primitive sublattice of an even
unimodular lattice, here in coordinates for `E_i × E_{Ni}`; Shioda–Mitani (1974) for the transcendental lattice of a
singular abelian surface as a binary form; Milgram's formula. At `N = 1`, `T` has the Gram matrix of `A₁ ⊕ A₁`, the
lattice `√2 · 𝓞_{ℚ(i)}` of §7.13.

### 6.9 Link C2: S44's Weil-type curves, with `E_i` as the genus-one member (6 Dec 2026, night; 2fa38be)

`S75/WeilTypeCurve.lean` joins S44 stage 5 (the curves `y² = x·h(x²)`, `[hand]` and `[script]` there) to the complex
multiplication behind §6.4.
- `onWeilCurve_weilAut`, `weilAut_weilAut`, `weilAut_neg_weilAut`: `σ_c(x, y) = (−x, cy)` with `c² = −1` preserves
  `y² = x·h(x²)`. Its square is the hyperelliptic involution, and `σ_{−c} = σ_c⁻¹`.
- `onWeilCurve_iff_short`, `pointMap_gaussCM_eq_weilAut`: **`y² = x³ + a₄x` is the member with `h = t + a₄`, and on
  its points TauCeti's `[i]` is `σ_ι`**. So `E_i : y² = x³ − x` is the genus-one curve of S44's family, and `σ` is
  its complex multiplication. `pullback_gaussCM_invariantDifferential`: `[i]*ω = iω` (TauCeti).
- `map_weilAut`, `map_weilAut_of_ne`, `onWeilCurve_map`: for `h` over `F` and `τ ∈ Aut(L/F)`,
  `τ ∘ σ_c = σ_{τc} ∘ τ`. An element moving `c` conjugates `σ_c` to `σ_c⁻¹`. This is the Galois law of `[i]`
  (`tate_gaussCM_galois`) in every genus, and on classes the swap `Γ_i ↦ Γ_{−i}` of §6.5.
- `mapSemilinear_weilForm`: **`σ*(xᵏ dx/y) = (−1)ᵏ c · xᵏ dx/y`** in Kähler differentials, through TauCeti's
  `KaehlerDifferential.mapSemilinear`. S44's `[hand]` eigenvalue computation is now a theorem.
- `weilSignature_eq`, `weilSignature_one`, `weilSignature_four`, `weilSignature_eq_iff`: among `k < g`, the
  eigenvalue `c` occurs `⌈g/2⌉` times and `−c` occurs `⌊g/2⌋` times. This gives `(1, 0)` at `g = 1` (complex
  multiplication) and `(2, 2)` at `g = 4` (Weil type), with `p = q` exactly when `g` is even.

TauCeti proves that `xᵏ dx/y`, `k < g`, span the regular differentials of `y² = f(x)`
(`weilDifferentialFiltration_zero_eq_span_of_sq_eq`). It works with Weil differentials, and the comparison with
Kähler differentials is not made here. With that comparison the counts above are the signature of `ℚ(i)` on `J(C)`.
The Galois element moving `c` exchanges the two eigenvalues, so it carries signature `(p, q)` to `(q, p)`, and the
Weil-type condition `p = q` is the one it preserves. Classical: Weil (1977) on abelian varieties of Weil type, and
the CM type of `E_i`.

## 7. T5: Weil's explicit formula and positivity (built, §7.4–§7.10; link-ups from §7.11)

`docs/WEIL-POSITIVITY-NOTES.md` was read, not edited. What is proved, by `L`-function (files in `S75/`):

| `L`-function | Route B′ (§7.5) | PaperLib's shape | Positivity, hypothesis | § | Commits |
|---|---|---|---|---|---|
| `ζ` | `zeta_rieszWeil` | `zetaExplicitFormula` | `weil_positivity_of_riemannHypothesis` (RH) | 7.5, 7.6 | 22f337c, b83ae49 |
| `ζ_K`, any `K` | `dedekind_rieszWeil` | `dedekindExplicitFormula` | `dedekind_weil_positivity_paperLib` (ERH) | 7.5, 7.7 | 22f337c, 6469f1f |
| `L(s, χ)`, primitive `χ ≠ 1` | `dirichlet_rieszWeil` | `dirichletExplicitFormula` | `dirichlet_weil_positivity_paperLib` (GRH for `χ`) | 7.8 | 0f4a78d |
| class group `χ ≠ 1` | `hecke_rieszWeil` | `heckeClassExplicitFormula` | `hecke_weil_positivity_paperLib` (`HeckeGRH`) | 7.9 | 7889920 |
| ray class `ψ ≠ 1` | `IsRayCompletion.rieszWeil` | `exists_rayClassExplicitFormula` | `rayClass_weil_positivity` (`HeckeGRH`) | 7.10 | 5fecd89 … 3eb2122 |
| `ℙⁿ`, `LG(N, 2N)` | from `ζ` | `cellular_explicitFormula`, `lagrangian_explicitFormula` | from RH | 7.4, 7.6 | 605c7d7, b83ae49 |
| Tate part `ζ_{ℚ(i)}(s − 1)⁴` of S62's central object | — | `tatePart_explicitFormula` | — | 7.11 | 1b6f30b |
| `L(s, χ)` from the ray class formula; S42's `classL`; `ζ_{ℚ(ζ₁₂)}` | — | `dirichletExplicitFormula_of_rayClass`, `heckeClassExplicitFormula_classL`, `dedekindExplicitFormula_twelve`, `zeroSide_twelve` | — | 7.12 | ab3ee66, dead4b9, 159d3b8, 03249c1 |

The history of the strand: §7.1–§7.3 (what exists, stages, paths through our framework), then §7.4–§7.10 in the
order built.

### 7.1 What exists (listed 6 Dec 2026)

- **Ours.** The prime side in Dirichlet form: `CauchyDirichlet/LogDerivation.lean` (`D_log = −d/ds`,
  `Λ = μ ⋆ D_log ζ`), `S73/LambdaWitt.lean:272` (`logDeriv_zeta`: von Mangoldt from the Witt logarithmic
  derivative), and T1's `logDeriv_arithmeticZeta_apply` (the prime side of any arithmetic zeta is its point counts).
  The local case is done: `Hub/RHPencil.lean` (`rh_iff_pencil_nonneg`) and T3 are the positivity criterion over a
  finite field, where the explicit formula is the Lefschetz trace formula. Numerics: `scripts/numerics/explicit_formula.py`
  (both sides for `L(11a, s)` and `L(Δ, s)`, agreeing to `10⁻³⁰` with the zeros up to height 32).
- **Mathlib.** `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` (`−ζ'/ζ = L(Λ, s)` on `Re s > 1`),
  `riemannZeta_ne_zero_of_one_le_re`, the functional equation of `completedRiemannZeta`, Mellin inversion.
- **TauCeti** (`NumberTheory/LFunctions/Zeros/`, `ls -R`): `Completion/RiemannZeta/Hadamard.lean`
  (`zetaEntireCompletion_hadamard`: the genus-one Hadamard product of `2ξ`; `re_logDeriv_zetaEntireCompletion_eq_tsum`:
  `Re ξ'/ξ(s) = Σ_ρ m_ρ Re 1/(s − ρ)`), the same for Dirichlet `L` (`Completion/Dirichlet/{Hadamard,LogDeriv}.lean`),
  zero counting (`Counting/`), the argument principle for `N(T)` (`RiemannVonMangoldt/Argument.lean`),
  `RiemannHypotheses.lean`, zero-free regions.
  - **Correction (6 Dec 2026, afternoon).** This bullet first said TauCeti has no explicit formula. That grep covered
    `LFunctions/` only. TauCeti on our pin proves the **first Riesz explicit formula, unconditionally**, by Mellin
    uniqueness. Listed (`ls`) on 6 Dec 2026: `NumberTheory/LSeries/RiemannZeta/`,
    `NumberTheory/DirichletCharacter/Primitive/Riesz/`, `NumberTheory/LFunctions/DedekindZeta/Riesz/`.
    - For `ζ`: `rieszRemainder_one_eq_riemannZetaRieszZeroSide` (`LSeries/RiemannZeta/FirstRieszSum.lean:37`). For
      `y ≥ 1`, `Σ_{n ≤ y} Λ(n)(y/n − 1) + (1 + γ)y − y log y = Σ_ρ m_ρ y^ρ/(ρ(1 − ρ)) + (trivial zeros) + log 2π`.
    - The same for primitive Dirichlet characters (`rieszRemainder_eq_rieszZeroSide`) and Dedekind zeta
      (`rieszRemainder_one_eq_dedekindZetaRieszZeroSide`).
    - **RH ⟺ one-sided `y^{1/2+ε}` bounds on far-out windows**: `riemannHypothesis_iff_forall_exists_windows`
      (`LSeries/RiemannZeta/Riesz/Windows.lean:75`). The converse uses Landau's argument in Alpöge's windowed form.
      The Riesz normalisation follows Alpöge's `Formalism.Gz`. These are formulas and equivalences, not his proof
      of RH.
    - `RiemannHypothesis.lean` in the same directory gives three equivalent forms of Mathlib's `RiemannHypothesis`,
      used in §7.4.

    The Riesz kernel `(y/n − 1)₊` is one-sided and not `C²`, so these do not give Weil's form for `u ∈ C²_c`, nor
    positivity, which needs `u ⋆ ũ`. They are an unconditional explicit formula on our pin all the same, and a
    candidate route to discharging E1 (§7.4).
- **PaperLib** (DeepMind formal-papers, AI-generated; searched 6 Dec 2026 afternoon). **E1 is proved there, for the
  Selberg class.** `IsSelbergClass.weilExplicitFormula`
  (`PaperLib/NumberTheory/SelbergClass/ExplicitFormula.lean:1039`): for `F` in the Selberg class and `u ∈ C²_c(ℝ, ℂ)`, with `û = bilatFourier u`,
  `Σ_ρ m_ρ û(ρ) = m_F (û(0) + û(1)) + (1/2π) ∫ û(1/2 + ir) (2 log Q_F + Σ_j λ_j (ψ + ψ̄)(λ_j(1/2 + ir) + μ_j)) dr
  − Σ_m m^{−1/2} (Λ_F(m) u(log m) + Λ̄_F(m) u(−log m))`; and `isSelbergClass_riemannZeta`
  (`SelbergClass/Basic.lean:1109`). The import closure is 10 PaperLib modules, 9,316 lines:
  `Analysis/Contour/{HigherOrderPole,WeightedArgument}`, `Analysis/SpecialFunctions/{ArctanResolvent,VerticalStirling}`,
  `NumberTheory/SelbergClass/{Basic,BilateralFourier,ExplicitFormula,HorizontalLogDeriv,LogDerivative,ZeroDensity}`.
  Grep of the crawled copies for `sorry`, `axiom` and megatheorem stubs: none. Pins differ: PaperLib Lean `v4.36.0`,
  TauCeti `d91980bd`; tau-track Lean `v4.37.0-rc1`, TauCeti `0ebf08ec` (`main-2026-12-01`).
- **TauCeti pieces for an own proof** (listed 6 Dec 2026): `OrderLE.logDeriv_eq_add_tsum`
  (`Analysis/Complex/Hadamard/OrderOne.lean:383`, `f'/f(z) = f'/f(0) + Σ_ρ m_ρ (1/(z − ρ) + 1/ρ)`),
  `summable_zetaZeroMult_div_one_add_norm_sq` (`Zeros/Completion/RiemannZeta/Multiplicity.lean:221`),
  `Analysis/Contour/Residue/VerticalLineShift.lean` (`integral_vertical_sub_eq_two_pi_mul_sum_residue`),
  `Analysis/Contour/Residue/SimplePole.lean`.

### 7.2 Stages

- **E1. The explicit formula for `ζ`.** For even `g ∈ C_c^∞(ℝ)` with `h(r) = ∫ g(x)e^{irx} dx`:
  `Σ_ρ h(γ_ρ) = h(i/2) + h(−i/2) − g(0) log π + (1/2π)∫ h(r) Re ψ(1/4 + ir/2) dr − 2 Σ_n Λ(n) n^{−1/2} g(log n)`.
  Route: integrate `h(−i(s − 1/2)) ξ'/ξ(s)` over the boundary of `−1 ≤ Re s ≤ 2`, `|Im s| ≤ T`; the zero side from
  TauCeti's Hadamard partial fractions, the prime side from Mathlib's `−ζ'/ζ = L(Λ)` on `Re s = 2`, the left edge from
  the functional equation, the horizontal edges from `N(T + 1) − N(T) ≪ log T` and the Hadamard bounds. The
  horizontal edges and the choice of `T` avoiding zeros are the main cost.
- **E2. Weil's criterion, the easy direction.** RH implies `W(g ⋆ g̃) ≥ 0` for every `g` (each `h(γ) = |ĝ(γ)|²`),
  a corollary of E1. The converse (Weil 1952; Bombieri 2000) needs test functions concentrated at a putative
  off-line zero; it is a separate project.
- **E3. The bridge to the local side.** State E1 for the arithmetic zeta of T1 with the prime side
  `(ζ_{−x} ⋆ ∂_p ζ_x)(pⁿ) = #X(𝔽_{pⁿ})`, so that the global formula and the finite-field one (pencil positivity)
  share their prime terms in one API.
- **E4. `L(Δ, s)` and `L(11a, s)`.** Needs Hadamard products for cusp-form `L`-functions; TauCeti's `Completion/`
  has them for `ζ` and Dirichlet `L` only (listing above). Mathlib's `ModularForm.Λ` is entire of finite order, so
  the Hadamard theorem TauCeti uses (`hadamard_of_orderLE_one`) should apply once the order bound is proved.

Classical: Riemann–von Mangoldt, Guinand (1948), Weil (1952), Bombieri (*Remarks on Weil's quadratic functional*,
2000). Rudnick and Sarnak (1996) for the Selberg-class form PaperLib proves.

**Routes for E1, after the PaperLib finding (for the owner's decision):**

- (A) Port PaperLib's closure into tau-track: 9.3k lines across a Lean and a TauCeti pin gap.
- (B) An own proof on TauCeti's contour API, vertical lines only: `I(−1) = −I(2)` by the functional equation, and
  `Σ_ρ m_ρ F(ρ) = I(2) − I(−1)` term by term from the Hadamard partial fractions, dominated by `Σ_ρ 1/|ρ|²`.
  Estimate 600–1000 lines.
- (C) Cite `IsSelbergClass.weilExplicitFormula` for `ζ` as a named input (true, proved in PaperLib; it does not
  contain E2's conclusion) and build E2 (RH ⇒ Weil positivity) and E3 (the bridge to T1's arithmetic zeta) on it.

Recommendation: C, then E3; B later if the owner wants the formula inside tau-track.

### 7.3 Paths through our framework (checked 6 Dec 2026, afternoon)

The owner asked whether E1 has a route through our framework, and whether the framework gives insight or direction
that PaperLib's formalisation does not.

**E1 itself: no shortcut.** The analytic heart is the same on every route: the Hadamard product of `ξ` (TauCeti) and a
contour shift with growth bounds on the horizontal edges (PaperLib's `HorizontalLogDeriv`, `VerticalStirling`). Our
framework holds the prime side (the Dirichlet algebra, Witt vectors), which is formal, and has no analysis to put in
their place. Route B of §7.2 is the only own route, and it would rebuild what PaperLib has.

**What the framework adds.** PaperLib's Selberg class has two proved members, `one` and `riemannZeta`, and nothing on
products, schemes, point counts, function fields or positivity (grep of the crawled closure for "positive definite"
and "criterion": none). Our framework adds four things.

1. *PaperLib's Euler-product axioms are our Witt families.* `eulerProduct_support` and `eulerProduct_eq` say
   `F = exp Σ b_F(n) n^{−s}` with `b_F` supported on prime powers. In our terms `F = arithmeticZeta x` with
   `n·b_F(pⁿ) = w_n(x_p)`, so **`Λ_F(pⁿ) = log p · w_n(x_p)`: the generalised von Mangoldt function is the ghost map
   weighted by `log p`** (`logDeriv_arithmeticZeta_apply` and `D_log = Σ_p log p · D_{v_p}`,
   `logDerivation_apply_eq_sum`). For the arithmetic zeta of a scheme, `Λ(pⁿ) = log p · #X(𝔽_{pⁿ})`. An Epstein
   zeta of class number > 1 (Davenport–Heilbronn, `docs/WEIL-POSITIVITY-NOTES.md`) has a functional equation and a
   Hadamard product but no Witt family, since its coefficients are not multiplicative.
2. *Functoriality: the explicit formula of every cellular scheme follows from that of `ζ`.* Witt addition is the
   Dirichlet product (`arithmeticZeta_add`), so the prime side is additive. The Tate twist `[p^j]` multiplies `w_n` by
   `p^{jn}`. With PaperLib's `û(s) = ∫ u(x)e^{(s−1/2)x} dx` it is `u ↦ u·e^{jx}`, `û ↦ û(· + j)`. For `X` with
   `x_p = Σ_j n_j[p^j]` (`ℙⁿ`, `LG(N, 2N)`, Grassmannians: `ζ_X = ∏_j ζ(s − j)^{n_j}`), summing PaperLib's formula
   over `u·e^{jx}` gives
   `Σ_j n_j Σ_ρ m_ρ û(ρ + j) = Σ_j n_j (û(j) + û(j + 1) + A(u·e^{jx}))
   − Σ_{p,k} log p · #X(𝔽_{pᵏ}) (p^{−k/2} u(k log p) + p^{−k(d + 1/2)} u(−k log p))`,
   with `A` PaperLib's archimedean term and `d = dim X`. The mirrored prime term carries `p^{−kd} #X(𝔽_{pᵏ})` because
   `n_{d−j} = n_j`, so Poincaré duality is the symmetry `u(x) ↔ u(−x)` of the formula. For `LG(N, 2N)` the counts are
   `natCard_lagrangianSubFq` (§9). Not formalised; a corollary of E1 for `ζ`, by linearity.
3. *The explicit formula is a supertrace; positivity is about a trace.* The model Witt vector `[1] + [p] − y_p` carries
   the Lefschetz signs `+, +, −` of `H⁰, H², H¹`. The explicit formula of `ζ(E, s)` is the signed sum of three
   formulas. Weil positivity is a statement about each weight piece with its sign removed, normalised to its own
   critical line `Re s = (w + 1)/2`. This is the parity of S49 (`(−1)^F`, supertrace against trace) acting on the
   explicit formula. In item 4 the positive form is built from `+w_d(y_p)`, the `H¹` piece with its sign removed.
4. *The function-field criterion, both directions, in point counts: `S75/WeilPencil.lean` (new).*
   - `pencilMat_eq_toeplitz`: when the roots are stable under `α ↦ q/α`, the Frobenius pencil of
     `Hub/RHPencil.lean` is the Toeplitz form `q^{min(i,j)} s_{|i−j|}` in the power sums of the roots.
   - `ghost_ofSeries_modelPoly`: at every prime, good or bad, the ghost components of `y_p` are
     `pᵏ + 1 − #(E mod p)(𝔽_{pᵏ})`. `ghost_modelPoly_eq_pow_add_pow`: over `ℂ` they are `αᵏ + βᵏ`.
   - **`weil_countToeplitz_nonneg_iff`: at a good prime, RH for `E mod p` holds iff the Toeplitz form
     `p^{min(i,j)} t_{|i−j|}`, with `t₀ = 2` and `t_d = p^d + 1 − #(E mod p)(𝔽_{p^d})`, is positive semidefinite.**
   - `countToeplitz_nonneg`: it is, by the Hasse bound.
   - After `cᵢ ↦ p^{i/2}cᵢ` the form is `Σ_d g(d) p^{−d/2} t_d` with `g = c ⋆ c̃`. That is Weil's `W(g ⋆ g̃)` on the
     lattice `ℤ·log p`, whose prime side is the point counts.

| Over `𝔽_p` (proved) | Over `ℚ` |
|---|---|
| test sequence on `ℤ·log p` | test function on `ℝ` |
| `t_d = p^d + 1 − N_d`, the ghost components | `Λ(m)` and the archimedean term |
| roots `α`, symmetry `α ↦ p/ᾱ` | zeros `ρ`, symmetry `ρ ↦ 1 − ρ̄` |
| `|α|² = p` | `Re ρ = 1/2` |
| Lagrange interpolation at `α`, `σα` (`rh_iff_pencil_nonneg`, ⇒) | Bombieri's concentrated test functions |
| finitely many roots: a finite Toeplitz form | infinitely many zeros: Bochner on `ℝ` |

The table is Weil's own (1952); what is ours is the reading through Witt vectors and the Siegel-index form of the
pencil. The links reach a classical result in item 4 (Weil's criterion over `𝔽_p`), and in item 2 they reach
Poincaré duality as the symmetry of the explicit formula.

**Direction.**

- (a) E2 with RH as a hypothesis: E1 and Mathlib's `RiemannHypothesis` give **Weil positivity for `ζ`**, and by item 2
  for every cellular scheme, each weight piece being `ζ` shifted. Built (§7.4). The owner keeps Alpöge's certified proof
  of RH out of the chain for now (6 Dec 2026), so RH stays an input to be discharged later.
- (b) E3 for cellular schemes (item 2), with point counts, `LG(N, 2N)` first.
- (c) The first non-cellular case, `ζ(E, s)`, needs `L(E, s)` in the Selberg class. Our nearest analytic inputs are
  `S42/GaussL.lean` and `S42/GaussPsiL.lean`: continuation and functional equation for the Hecke characters `αⁿ`
  (`4 ∣ n`) and `ψ` (`η(4z)⁶`) of `ℚ(i)`, but not yet the weight-2 character of 32a. GRH for `L(E, s)` stays a
  hypothesis.
- (d) The converse (Weil, Bombieri) has its proved model in `rh_iff_pencil_nonneg`; it is a separate project.

Recommended order: the bridge lemma of item 1 in Lean (`Λ_x` supported on prime powers, `Λ_x(pⁿ) = log p · w_n(x_p)`),
then (a), then (b).

### 7.4 Built: the explicit formula on Witt families, E2 from RH as a hypothesis (605c7d7)

Four files in `tau-track/TauTrack/S75/`, standard axioms throughout. The only unproved inputs are named: E1 for `ζ`
(`ZetaExplicitFormula`) and, for positivity, Mathlib's `RiemannHypothesis`, as a hypothesis.

**`WittVonMangoldt.lean`: the bridge lemma.** For a Witt family `x`, `Λ_x := ζ_x⁻¹ ⋆ D_log ζ_x` over `ℝ`.
- `mul_valDerivation_eq_ofPowerSeries`: for multiplicative `f, g` with `g ⋆ f = 1`, `g ⋆ D_{v_p} f` is the local factor
  at `p` of `bell_p(g) · θ bell_p(f)`. The logarithmic derivative at `p` is local: the prime-to-`p` part drops out.
- `wittVonMangoldt_apply_prime_pow`: **`Λ_x(pᵏ) = log p · w_k(x_p)`**; `wittVonMangoldt_apply_of_not_isPrimePow`:
  `Λ_x` vanishes off prime powers.
- `wittVonMangoldt_add`, `wittVonMangoldt_sum`; `wittVonMangoldt_spec_int`: `Λ_{[1]} = Λ`.
- `wittVonMangoldt_cellular`: `Λ_x(n) = Λ(n) Σ_i n^{e_i}` for `x_p = Σ_i [p^{e_i}]`.
- `wittVonMangoldt_hasseWeil_apply_prime_pow`: **`Λ_E(pᵏ) = log p · #(E mod p)(𝔽_{pᵏ})` at every prime**, good or bad.

**`PaperLibZeta.lean`: the citation check (retired 8 Dec 2026).** Deleted once `S75/ArchCompare.lean` proved E1
for `ζ` on our pin, so that no third-party text remains in the package. While it existed, PaperLib's definitions for its `riemannZeta` record, copied with the
fields substituted literally, are our objects:
- `paperXiZeta_eq`: PaperLib's `ξ` (a punctured limit of `s(s − 1)(π^{−1/2})^s Γ(s/2) ζ(s)`) is TauCeti's
  `zetaEntireCompletion` at every point;
- `paperGenVonMangoldtZeta_eq`: its `genVonMangoldt` is `Λ`;
- `paperArchKernelZeta_eq`: its archimedean kernel is `−log π + ½(ψ + ψ̄)(1/4 + ir/2)`.

**`ExplicitFormula.lean`: E1 as a named input, and E2.**
- `bilatFourier` is PaperLib's `û(s) = ∫ u(x)e^{(s − 1/2)x} dx`. `ExplicitFormulaFor ξ pole arch a b` is the shape
  `Σ_ρ m_ρ û(ρ) = pole(u) + arch(u) − Σ_m m^{−1/2}(a(m)u(log m) + b(m)u(−log m))` for all `u ∈ C²_c`.
- `ZetaExplicitFormula` is that shape for `ζ`, transcribing PaperLib's `IsSelbergClass.weilExplicitFormula` at
  `riemannZeta`, ingredient by ingredient as checked above. It is true (PaperLib's proof), and it is an identity, so it
  does not contain E2's conclusion.
  - Witnesses: the shape holds for the constant `L`-function `1` (`explicitFormulaFor_one`). It fails for a pole with
    no zeros and no primes (`not_explicitFormulaFor_pole_only`, with a smooth bump): the pole must be paid for by
    zeros or primes.
- `bilatFourier_mul_exp`: **the Tate twist** `u·e^{wx}` has transform `û(· + w)`.
  `zetaExplicitFormula_twist`: E1 for `ζ(s − j)`, with prime coefficients `Λ(m) m^{±j}`.
- `bilatFourier_weilConv_weilAdjoint`: **on `Re s = 1/2`, `(u ⋆ ũ)^ = |û|²`**, for `ũ(x) = conj u(−x)`
  (Fubini through Mathlib's `integral_convolution`).
- `re_eq_half_of_zetaEntireCompletion_eq_zero`: under RH every zero of `ξ` is on the line (TauCeti's strip and
  `riemannHypothesis_iff_mem_Ioo`).
- `zetaZeroSide_weilConv_nonneg`: under RH, `Σ_ρ m_ρ |û(ρ)|² ≥ 0`.
- **`weil_positivity`: RH (hypothesis) and E1 (named input) give `W(u ⋆ ũ) ≥ 0`** for every `u ∈ C²_c`, where `W` is
  the pole, archimedean and prime side.

**`CellularExplicit.lean`: E3 for cellular schemes, from E1 alone.**
- `cellular_explicitFormula`: for `x_p = Σ_{i ∈ s} [p^{e_i}]`, the sum of the twisted formulas, prime side `Λ_x`.
- `sum_vonMangoldt_div_pow_of_duality`: **Poincaré duality is the symmetry `u(x) ↔ u(−x)`.** If an involution `σ` of
  the cells has `e(σi) + e(i) = d`, the mirrored coefficient is `m^{−d} Λ_x(m)`.
- `projective_explicitFormula` (`d = n`), `lagrangian_explicitFormula` (`d = Σ_{k<N}(k + 1)`, the complement
  `S ↦ [N] \ S` as duality), with `Λ(pᵏ) = log p · #ℙⁿ(𝔽_{pᵏ})` and `log p · #LG(N, 2N)(𝔽_{pᵏ})`
  (`wittVonMangoldt_projective_prime_pow`, `wittVonMangoldt_lagrangian_prime_pow`).

**What this says, in one line.** On the Witt families, the explicit formula is linear: its prime side is
`log p` times the ghost components, so the point counts. The Tate twist acts on test functions as a character, and
Poincaré duality acts as `x ↦ −x`. Positivity is the statement that, on the critical line, the transform of `u ⋆ ũ`
is a square.

**Not built, and the routes to discharge E1.**
- E1 itself: built later the same day by route B′, for `ζ` and for `ζ_K`, with no PaperLib input (§7.5). The
  straddling problem first noted here does not arise: the zero weight is even, so the Riesz formula at `|x|` covers
  both sides at once.
- The converse (RH from positivity): §7.3 (d).
- `ζ(E, s)` (§7.3 (c)): needs `L(E, s)` in the Selberg class; GRH for `L(E, s)` stays a hypothesis.

### 7.5 Built: route B′, Weil's explicit formula for `ζ` and `ζ_K` from the Riesz formula (6 Dec 2026, afternoon)

The owner asked to fold `ξ_K` into route B′ and carry it along. Three files in `tau-track/TauTrack/S75/`, standard
axioms throughout (`#print axioms` on seventeen theorems). **There is no named input.** E1 is a theorem on our pin, in the
form below, for `ζ` and for the Dedekind zeta function of every number field. The only analytic input is TauCeti's
unconditional first Riesz formula (§7.1, correction). RH, and ERH for `K`, are hypotheses, used only for positivity.

**The idea.** Put `x = log y` and `L = D² − 1/4`. Three facts carry the proof.
- `L e^{(ρ−1/2)x} = −ρ(1 − ρ) e^{(ρ−1/2)x}`. The weight `1/(ρ(1 − ρ))` in TauCeti's zero series
  `Σ_ρ m_ρ y^ρ/(ρ(1 − ρ))` is the inverse eigenvalue, so pairing the series with `L u` returns `−Σ_ρ m_ρ û(ρ)`.
  On the line, `ρ(1 − ρ) = 1/4 + γ²`. This is the Laplace eigenvalue `s(1 − s)` of `y^s` on the upper half-plane:
  conjugated by `y^{1/2}`, `y² d²/dy²` becomes `L`.
- The Riesz ramp is a Green kernel: `e^{−x/2}(e^x/n − 1)₊ = n^{−1/2} k(x − log n)`, `k(t) = 2 sinh(t/2)·1_{t ≥ 0}`,
  and `k` solves `L k = δ`. Pairing with `L u` gives `n^{−1/2} u(log n)`: each prime power is a point source.
- The zero weight `W(x) = e^{−x/2} Σ_ρ m_ρ e^{ρx}/(ρ(1 − ρ))` is even, because the zeros are symmetric under
  `ρ ↦ 1 − ρ`. The Riesz formula, proved for `y ≥ 1` (`x ≥ 0`), therefore gives `W` on all of `ℝ` at `|x|`.

**Result.** For every `u ∈ C²_c(ℝ, ℂ)`:

`Σ_ρ m_ρ û(ρ) = −Σ_n Λ(n) n^{−1/2} (u(log n) + u(−log n)) − ∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`,

with:
- for `ζ`: `E(y) = y(1 + γ) − y log y − G(y) − log 2π`;
- for `ζ_K`: `E_K(y) = y(1 + γ_K) − y log y − G_K(y) − c_K − (r₁ + r₂ − 1)(1 + log y)`, prime side
  `Λ_K(n) = Σ_{N𝔞 = n} Λ(𝔞)`.

Here `G = G(2,2)` is the trivial-zero correction `Σ_{k ≥ 1} −y^{−2k}/(2k(2k + 1))`, `G_K = r₁G(2,2) + r₂G(1,1)`,
`γ_K` is the Euler–Kronecker constant, and `c_K` is the finite part of `ζ_K′/ζ_K` at `0`. The last integral is the
archimedean term. It carries the poles at `0, 1` and the gamma factor together, in one pairing with `L u`.

**`WeilLaplacian.lean`.** `weilLap u = u″ − u/4`, `greenKernel`.
- `integral_cexp_mul_weilLap`: `∫ e^{(s−1/2)x} (L u) = −s(1 − s) û(s)`. One antiderivative,
  `e^{cx}u′ − c e^{cx}u`.
- `integral_greenKernel_mul_weilLap`: `∫ k(x − a) (L u) = u(a)`; `integral_greenKernel_neg_mul_weilLap`, its mirror.

**`RieszWeil.lean`.**
- `integral_rieszWeight_mul_weilLap`: `∫ W · L u = −Σ_ρ m_ρ û(ρ)`, for any entire `f` of order `< 2` with zeros in
  `0 < Re s < 1`. The sum is termwise, dominated by `Σ_ρ m_ρ/|ρ(1 − ρ)| < ∞` (TauCeti) and
  `|e^{(ρ−1/2)x}| ≤ e^{|x|/2}`.
- `rieszWeight_neg`: `W` is even when the zero multiset is symmetric.
- `cexp_mul_max_eq_greenKernel`: the ramp is the Green kernel.
- **`zeroSide_eq_of_riesz`**: the generic step. An entire `f` of order `< 2`, with zeros in the strip symmetric
  under `ρ ↦ 1 − ρ`, that satisfies a first Riesz formula with coefficients `a(n)` and remainder `E` satisfies
  Weil's formula above.
- **`zeta_rieszWeil`**: Weil's explicit formula for `ζ`, from `rieszRemainder_one_eq_riemannZetaRieszZeroSide`.
- `dedekindXi` (`ξ_K = s(s − 1)Λ_K`, entire); `dedekindXi_one_sub`: `ξ_K(1 − s) = ξ_K(s)`, from TauCeti's
  `completedDedekindZeta_one_sub` and `ξ_K(0) = ξ_K(1)`; `re_mem_Ioo_of_dedekindXi_eq_zero`: the strip, from
  TauCeti's `Re ρ < 1` and the symmetry.
- **`dedekind_rieszWeil`**: Weil's explicit formula for `ζ_K`, from `rieszRemainder_one_eq_dedekindZetaRieszZeroSide`.
- **`zeta_weil_positivity`** (RH a hypothesis) and **`dedekind_weil_positivity`** (`DedekindERH K` a hypothesis): the
  prime and archimedean side of `u ⋆ ũ` is `≥ 0`. `re_eq_half_of_dedekindXi_eq_zero` passes from TauCeti's ERH,
  stated for the zeros of `ζ_K` in the strip, to the zeros of `ξ_K`: a zero of the entire completion has positive
  order in `ζ_K` (`meromorphicOrderAt_continuedL_pos_of_entireCompletion_eq_zero`).

**What changed.**
- Positivity no longer needs E1 as an input. `weil_positivity` (§7.4) used the named input `ZetaExplicitFormula`.
  `zeta_weil_positivity` uses nothing but RH.
- PaperLib's archimedean form was not derived here; `ZetaExplicitFormula` stayed a named input for its own shape,
  `û(0) + û(1) + (1/2π)∫ û(1/2 + ir) K(r) dr`. The identity
  `−∫ e^{−|x|/2} E(e^{|x|}) (L u) = û(0) + û(1) + (1/2π)∫ û(1/2 + ir) K(r) dr` makes it a theorem: built in §7.6.
- `ζ_K` is carried along: the same file gives Weil's formula and ERH-positivity for every number field.

**`DedekindWitt.lean`: the prime side of `ζ_K` is the Witt vector of `Spec 𝓞_K`.**
- `normCoeff_vonMangoldt_prime_pow_eq_sum`: `Λ_K(pᵏ) = log p · Σ_{𝔭 ∣ p, f_𝔭 ∣ k} f_𝔭`, `log p` times
  `#Spec(𝓞_K/p)_red(𝔽_{pᵏ})`. An ideal of norm `pᵏ` with nonzero weight is `𝔭ʲ` with `f_𝔭 j = k`, of weight
  `log N𝔭 = f_𝔭 log p`.
- **`normCoeff_vonMangoldt_prime_pow`: `Λ_K(pᵏ) = log p · w_k(x_p)`** for the Hub's `numberFieldWitt`
  (`x_p = Σ_{𝔭 ∣ p} V_{f_𝔭}[1]`); `normCoeff_vonMangoldt_eq_zero_of_not_isPrimePow`.
- With `dedekind_rieszWeil`, the prime side of Weil's formula for `ζ_K` is the ghost components of `Spec 𝓞_K`, as
  for the cellular schemes of §7.4 (STRUCTURES 1.76's bridge lemma, here at the level of `ζ_K`).

**On the history (the owner's remark that Dedekind had worked this out).**
- Dedekind (1871, 1877): `ζ_K`, unique factorisation of ideals, and the analytic class number formula (the residue
  at `s = 1`).
- Hecke (1917): the continuation and functional equation of `ζ_K`, so `ξ_K(1 − s) = ξ_K(s)`.
- Landau (1918): the prime ideal theorem with an explicit formula.
- Weil (1952): the explicit formula as a distribution identity, and positivity.
- Where the zeros of `ζ_K` lie (ERH) is open, as RH is. What comes "a different way" here is E1, from the Riesz formula,
  not RH.

Classical: Riemann (1859), von Mangoldt (1895), Landau (1908, 1918), Dedekind (1871, 1877), Hecke (1917),
Guinand (1948), Weil (1952). For `λ = s(1 − s)` as the eigenvalue of `y^s`: Maass (1949), Selberg (1956). Our links
reach Weil's explicit formula for `ζ_K` as a theorem from a Riesz formula. The pairing is a Sturm–Liouville
computation with `L = D² − 1/4`: the zeros are eigenfunctions, and the primes are point sources of its Green kernel.

### 7.6 Built: PaperLib's archimedean form from ours, so E1 in PaperLib's shape is a theorem (6 Dec 2026, evening)

At the owner's request (evening of 6 Dec). Route B′ (§7.5) gave Weil's formula with the archimedean term as one integral
against `L u`. PaperLib writes the same term as `û(0) + û(1) + (1/2π)∫ û(1/2 + ir) K(r) dr`, with
`K(r) = −log π + Re ψ(1/4 + ir/2)`. Three files show the two agree:
- `S75/ArchFourier.lean` evaluates PaperLib's term;
- `S75/ArchByParts.lean` evaluates ours;
- `S75/ArchCompare.lean` matches them.

So **`ZetaExplicitFormula` is now a theorem (`zetaExplicitFormula`)**, and the §7.4 results that took it as an input hold
unconditionally.

**The identity.** For `u ∈ C²_c(ℝ, ℂ)` and its even part `v(t) = u(t) + u(−t)`:
`û(0) + û(1) + (1/2π)∫ û(1/2 + ir) K(r) dr = −∫ e^{−|x|/2} E(e^{|x|}) (L u)(x) dx`
(`zetaPoleSide_add_zetaArchSide`).

**PaperLib's side, by Fourier inversion and Gauss's series (`ArchFourier.lean`).**
- `ĝ(r) = û(1/2 + ir) = ∫ u(x) e^{irx} dx`. Since `e^{irx}` is an eigenfunction of `L` with eigenvalue `−(1/4 + r²)`,
  `(1/4 + r²)|ĝ(r)| ≤ ∫|L u|` (`norm_critFourier_le`). So `ĝ` is integrable, and Mathlib's inversion theorem gives
  `(1/2π)∫ ĝ(r) e^{−irt} dr = u(t)` (`integral_critFourier_mul_cexp`).
- For `a > 0`, `1/(a ± ir) = ∫_0^∞ e^{−(a ± ir)t} dt`. By Fubini, `(1/2π)∫ ĝ(r)/(a ± ir) dr = ∫_0^∞ e^{−at} u(±t) dt`
  (`one_div_two_pi_mul_integral_critFourier_div_add`, `_sub`).
- Gauss's series `ψ(s) = −γ + Σ_n (1/(n+1) − 1/(s+n))` (TauCeti's `Complex.digamma_eq_gaussSeries`) at
  `s = 1/4 + ir/2` gives `K(r) = −log π − γ + Σ_n T_n(r)`, where `b = 2n + 1/2` and
  `T_n(r) = 1/(n+1) − 1/(b + ir) − 1/(b − ir)` (`zetaArchKernel_eq_tsum`).
  `T_n` is real, `(r² − 3b/2)/((n+1)(b² + r²))`.
- The sum and the integral are swapped by `Σ_n ∫|ĝ T_n| < ∞`. The bound is `O((n+1)^{−2})`, from `r²|ĝ| ≤ ∫|L u|` and
  `∫(b² + r²)^{−1} = π/b`.
- Result (`hasSum_zetaArchSide`):
  `(1/2π)∫ ĝ K + (log π + γ) u(0) = Σ_n (u(0)/(n+1) − ∫_0^∞ e^{−(2n+1/2)t} v)`.

**Our side, by parts against `L` (`ArchByParts.lean`).**
- Fold `x ↦ −x`: the integral is over `t > 0` against `L v`. Since `v′(0) = 0`, integrating by parts gives
  `∫_0^∞ h · L v = h′(0) v(0) + ∫_0^∞ (L h) v`.
- `e^{−t/2}E(e^t)` is a sum of four kinds of term, each an eigenfunction of `L` or close to one:
  - `e^{±t/2}` (eigenvalue 0): only the boundary term survives;
  - `t e^{t/2}` (`L` gives `e^{t/2}`): this is `−∫_0^∞ e^{t/2} v`;
  - the gamma correction's terms `e^{−(2k+1/2)t}/(2k(2k+1))` (eigenvalue `(2k+1/2)² − 1/4 = 2k(2k+1)`): the eigenvalue
    cancels the coefficient, leaving `∫_0^∞ e^{−(2k+1/2)t} v` and a boundary term.
- Result (`hasSum_rieszArch_zetaRieszMain`):
  `∫ e^{−|x|/2}E(e^{|x|}) L u − (γ − 1 + log 2π) u(0) + ∫_0^∞ e^{t/2} v
  = Σ_n (∫_0^∞ e^{−(2n+5/2)t} v − (1/(2n+2) + 1/(2n+3)) u(0))`.

**The match (`ArchCompare.lean`).**
- The two series are the same up to a shift of one index: `2(n+1) + 1/2 = 2n + 5/2`.
- The shift leaves `∫_0^∞ e^{−t/2} v`. With `∫_0^∞ e^{t/2} v` this is `û(0) + û(1)` (`zetaPoleSide_eq_integral`), so the
  poles at `0` and `1` come out of the archimedean factor.
- The constants cancel by `Σ_n (1/(n+2) − 1/(2n+2) − 1/(2n+3)) = −log 2` (`hasSum_neg_log_two`) and `log 2π = log 2 + log π`.

**What changed.**
- `zetaExplicitFormula : ZetaExplicitFormula`. PaperLib's statement for `ζ`, in its own shape, is proved on our pin from
  TauCeti's Riesz formula. No PaperLib theorem is used.
- `weil_positivity_of_riemannHypothesis`: Weil's functional `W(u ⋆ ũ)` in PaperLib's form is `≥ 0` under RH, with no
  other input.
- CellularExplicit: the explicit formulas of the cellular schemes (`cellular_explicitFormula`, `ℙⁿ`, `LG(N, 2N)`) no
  longer take E1 as a hypothesis.
- The named input `ZetaExplicitFormula` stays a definition: it is the statement, and its witnesses (§7.4) still check
  the shape.

Classical: Gauss (1812) for the series of `ψ`; Weil (1952) for the explicit formula; Barner (1981) and Bombieri (2000)
for the archimedean term as a series over the trivial zeros. Our links reach the standard archimedean term of Weil's
formula from a Sturm–Liouville computation, with `L = D² − 1/4`. The gamma correction's terms are eigenfunctions, and
their eigenvalues `2k(2k+1)` are exactly the Riesz denominators. The trivial zeros `−2k` sit at the same places on both
sides.

### 7.7 Built: PaperLib's shape for `ζ_K`, every number field (6 Dec 2026, evening)

At the owner's request, after §7.6. PaperLib's completion is `Q^s ∏_j Γ(λ_j s + μ_j) L(s)`, and its archimedean kernel is
`2 log Q + Σ_j λ_j(ψ(λ_j(1/2 + ir) + μ_j) + conj)`. For `ζ_K`, Hecke's completion
`|d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} ζ_K(s)` gives:
- `Q = |d_K|^{1/2} π^{−r₁/2} (2π)^{−r₂}`;
- `r₁` factors `Γ(s/2)` and `r₂` factors `Γ(s)`.

This is `dedekindArchKernel`, and its `K = ℚ` case is `ζ`'s kernel (`dedekindArchKernel_rat`).

**`DedekindExplicitFormula K` is a theorem (`dedekindExplicitFormula`)**: zeros of `ξ_K`, the polar term `û(0) + û(1)`,
the archimedean term and the prime side `Λ_K`. Four files:
- `S75/ArchGamma.lean`. PaperLib's term for one factor `Γ(λs + μ)`, any `λ > 0`, `μ ≥ 0` (`hasSum_gammaArchSide`):
  `(1/2π)∫ û(1/2 + ir) λ(ψ + ψ̄) dr + 2λγ u(0) = Σ_n (2λ u(0)/(n+1) − ∫_0^∞ e^{−b_n t} v)`, with `b_n = (n + μ)/λ + 1/2`.
  Here `b_n` is the distance from the critical line to the trivial zero `−(n + μ)/λ`. The domination is
  `O((n+1)^{−2})`, from `n + 1 ≤ (λ + 2) b_n`. `ζ`'s case is `λ = 1/2`, `μ = 0`.
- `S75/ArchByPartsDedekind.lean`. Our side, by parts (`hasSum_rieszArch_dedekindRieszMain`).
  - `E_K` is a linear combination of `y`, `y log y`, `G(2,2)`, `G(1,1)`, `1` and `log y`, and `rieszArch` is linear in
    `E` (`rieszArch_add`, `rieszArch_smul`).
  - The table: `y ↦ u(0)`, `1 ↦ −u(0)`, `y log y ↦ 2u(0) + ∫_0^∞ e^{t/2} v`, `log y ↦ 2u(0) − ∫_0^∞ e^{−t/2} v`.
  - One gamma-correction lemma covers every `G(a,d)` (`hasSum_neg_rieszArch_rieszGammaCorrection`): the term
    `e^{−(a+dn+1/2)t}` is an eigenfunction with eigenvalue `(a+dn)(a+dn+1)`, its Riesz denominator.
- `S75/DedekindOrigin.lean`. **The finite part of `ζ_K'/ζ_K` at `0`** (`logDerivFinitePart_dedekindZetaC_zero`):
  `c_K = n(γ + log 2π) − log |d_K| − γ_K`, with `n = [K : ℚ]` and `γ_K` the Euler–Kronecker constant. For `ℚ` it is
  `ζ'(0)/ζ(0) = log 2π`.
  - From `ξ_K(1 − s) = ξ_K(s)`: `ξ_K'/ξ_K(0) + ξ_K'/ξ_K(1) = 0` (`logDeriv_dedekindXi_zero_add_one`).
  - TauCeti's evaluations of both sides are private. They are reproduced here, with credit, as
    `logDeriv_dedekindXi_zero_eq` and `logDeriv_dedekindXi_one_eq`, together with `Γ_ℝ'/Γ_ℝ(1)`, `Γ_ℝ'/Γ_ℝ(2)` and
    `Γ_ℂ'/Γ_ℂ(1)`.
- `S75/ArchCompareDedekind.lean`. The match (`zetaPoleSide_add_dedekindArchSide`), place by place:
  - a real place by `ζ`'s shift and `−log 2`;
  - a complex place by the shift `n + 1/2 → n + 3/2` and `Σ_n (1/(n+2) − 1/(n+1)) = −1`;
  - each shift leaves one `∫_0^∞ e^{−t/2} v`. These `r₁ + r₂` integrals, less the one in `û(0)`, are absorbed by the
    term `−(r₁ + r₂ − 1) t e^{−t/2}` of `E_K`, which comes from the zero of order `r₁ + r₂ − 1` of `ζ_K` at `0`;
  - the discriminant cancels through `c_K`.
  Then `dedekindExplicitFormula` follows from `dedekind_rieszWeil`, since `Λ_K` is real
  (`conj_normCoeff_vonMangoldt`). `dedekind_weil_positivity_paperLib` gives PaperLib's `W_K(u ⋆ ũ) ≥ 0` under ERH
  for `K`, a hypothesis.

Classical: Hecke (1917) for `Λ_K` and its functional equation; Weil (1952); Barner (1981) for the archimedean term of a
number field as a sum over trivial zeros; Ihara (2006) for `γ_K`. The formula for `c_K` is the classical expression of
`ζ_K'/ζ_K` at `0` through the functional equation. Our links reach PaperLib's form of Weil's explicit formula for
every number field. Two things fit the Sturm–Liouville picture: the order of the zero of `ζ_K` at `0` is the size of a
Jordan block of `L` at eigenvalue `0`, and each trivial zero is an eigenfunction.

### 7.8 Built: PaperLib's shape for Dirichlet `L`-functions, real and complex characters (6 Dec 2026, evening)

At the owner's request, after §7.7. Let `χ ≠ 1` be a primitive Dirichlet character of conductor `N` and parity `a`
(`0` even, `1` odd). TauCeti's completion is `ξ_χ(s) = N^{s/2} Γ_ℝ(s + a) L(s, χ)` (`dirichletData`). In PaperLib's
form this is `Q = (N/π)^{1/2}` with one factor `Γ(s/2 + a/2)`, so the kernel is
`log(N/π) + ½(ψ(1/4 + a/2 + ir/2) + conj)` (`dirichletArchKernel`). There is no pole.

**`DirichletExplicitFormula χ` is a theorem for every primitive `χ ≠ 1` (`dirichletExplicitFormula`)**: zeros of
`ξ_χ`, no polar term, the archimedean term, and the prime side `χ(n)Λ(n)` against `u(log n)` with its conjugate against
`u(−log n)`.

**What is new for a complex `χ`.** The zeros are not symmetric under `ρ ↦ 1 − ρ`. The functional equation sends the
zeros of `ξ_χ` to those of `ξ_χ̄`, and complex conjugation sends them back, so the symmetry is `ρ ↦ 1 − ρ̄`. The zero
weight `W(x) = Σ_ρ m_ρ e^{(ρ−1/2)x}/(ρ(1 − ρ))` is then conj-even, `W(−x) = conj W(x)`, rather than even, and the prime
side pairs `χΛ` with `conj(χΛ)`, as in PaperLib. Folding the integral onto `t > 0` leaves the odd part of the weight,
and integrating by parts it gives a boundary term in `u′(0)`, with coefficient `(c − c̄) − (κ − κ̄)`. Here
`κ = L′/L(1, χ)` and `c` is the finite part of `L′/L(s, χ)` at `s = 0`. The coefficient vanishes because
`Im c = Im κ`, which is the functional equation again.

Five files:
- `S75/RieszConj.lean`: the conj-even weight `conjArchWeight` and its pairing `rieszArchConj`; for a real `E` it is
  `rieszArch` (`rieszArchConj_of_real`). `archRieszMain κ c m δ` is TauCeti's archimedean main term
  `κy − G(δ, 2) − (c + m(1 + log y))`.
- `S75/RieszWeilDirichlet.lean`: route B′ for `χ`, real or complex (`dirichlet_rieszWeil`). The generic step
  (`zeroSide_eq_of_riesz_conj`) needs `E(1)` real for the weight to be continuous at `0`; the symmetry forces it,
  since `W(0) = E(1)`. Under GRH for `χ`, a hypothesis, `dirichlet_weil_positivity`.
- `S75/ArchByPartsDirichlet.lean`: our side by parts (`hasSum_rieszArchConj_archRieszMain`). The gamma correction's
  term `e^{−(δ+2n+1/2)t}` is an eigenfunction with eigenvalue `(δ + 2n)(δ + 2n + 1)`, its Riesz denominator.
- `S75/DirichletOrigin.lean`: **the finite part of `L′/L(s, χ)` at `0`** (`logDerivFinitePart_LFunction_zero_eq`),
  `FP_{s=0} L′/L(s, χ) = −conj(L′/L(1, χ)) + γ − log(N/2π)`, for both parities. From `ξ_χ′/ξ_χ(0) = −conj(ξ_χ′/ξ_χ(1))`
  (`logDeriv_dirichletXi_zero`); the two gamma values are `Γ_ℝ′/Γ_ℝ` at `1` and `2` in both parities, since
  `{1 + a, δ} = {1, 2}`. Checked numerically to 20 digits for `χ₄`, the quadratic and the quartic character mod 5, and
  the cubic character mod 7 (not asserted).
- `S75/ArchCompareDirichlet.lean`: the match (`dirichletArchSide_eq`).
  - The formula for `c` does two jobs: it kills the `u′(0)` term, and it turns `κ`, `c` into PaperLib's `log(N/π)`.
  - Odd `χ`: no zero at `0`, and the rates agree with no shift (`2n + 3/2`). The constants close by the alternating
    harmonic series `Σ_n (1/(n+1) − 1/(2n+1) − 1/(2n+2)) = −log 2` (`hasSum_one_div_add_one_sub_neg_log_two`, from
    Mathlib's Euler–Mascheroni sequence).
  - Even `χ`: the rates shift by one (`2n + 1/2` against `2n + 5/2`), as for `ζ`. The shift leaves `∫_0^∞ e^{−t/2} v`,
    which the simple zero of `L(s, χ)` at `0` absorbs (the Jordan block `t e^{−t/2}`). The constants close by `ζ`'s
    `−log 2`.
  - Then `dirichletExplicitFormula` follows from `dirichlet_rieszWeil`, and `dirichlet_weil_positivity_paperLib` gives
    PaperLib's `W_χ(u ⋆ ũ) ≥ 0` under GRH for `χ`, a hypothesis.

Classical: Dirichlet (1837); Hurwitz and Hecke for the functional equation; Davenport, *Multiplicative Number Theory*,
ch. 9, 12 and 19. The finite part is Davenport's constant `b(χ)` in the explicit formula for `ψ(x, χ)`; for a real
character it is `−L′/L(1, χ) + γ − log(N/2π)`, the analogue of `ζ′(0)/ζ(0) = log 2π`. Weil (1952) for the explicit
formula with `b = conj a`. Our links reach PaperLib's form for every primitive Dirichlet character. In the
Sturm–Liouville picture the symmetry `ρ ↦ 1 − ρ̄` appears as one boundary term at `x = 0`, and its vanishing is
`Im b(χ) = Im L′/L(1, χ)`.

### 7.9 Built: PaperLib's shape for the ideal class characters of a number field (6 Dec 2026, night)

At the owner's request, after §7.8. The scope is a character `χ ≠ 1` of the ideal class group of a number field `K`
(an unramified Hecke character of finite order; in TauCeti, a ray class character of modulus one). Ramified
characters are done in §7.10.

**`HeckeClassExplicitFormula χ` is a theorem for every such `χ` (`heckeClassExplicitFormula`).** Its four sides are:
- the zeros of `ξ_χ(s) = |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} L(s, χ)`;
- no polar term;
- the archimedean term of `ζ_K` (`dedekindArchSide K`), since the gamma factor is the same;
- the prime side `Σ_{N𝔞 = n} χ(𝔞)Λ(𝔞)` (TauCeti's `rieszCoeff`) against `u(log n)`, with its conjugate against
  `u(−log n)`.

Under GRH for `χ` (TauCeti's `HeckeGRH`, a hypothesis), `hecke_weil_positivity_paperLib` gives `W_χ(u ⋆ ũ) ≥ 0`.

**What was listed first (6 Dec 2026).**
- TauCeti, at our pin and at upstream `main` (`742227b84b`, 6 Dec 15:09 UTC): there is no completion or functional
  equation of `L(s, χ)` for ray class characters of a general `K`. There are:
  - the functional equation of each class's completed partial zeta function (`completedPartialZeta_one_sub`);
  - the Hecke Riesz remainder;
  - Grössencharacter theta series and Gauss sums;
  - boundary nonvanishing on `Re s ≥ 1`, which excludes `s = 1` when `χ² = 1`.
- Mathlib: the Euler product only.
- Our corpus and `morley-smith-formal` (`origin/main`): Hecke functional equations only for particular fields (S42:
  `ℚ(i)` and the class `L`-functions of imaginary quadratic fields; S69: `ℚ(ζ₁₂)`).
- PaperLib proves the general case (below). We used none of it.

Six files:
- `S75/HeckeClassXi.lean`: the completion (`heckeClassXi`).
  - `ξ_χ = Σ_c χ(c) Z(I_c, ·)` through TauCeti's completed partial zeta functions. It is entire because the residues
    at `0` and `1` do not depend on the class and `Σ_c χ(c) = 0`.
  - The functional equation `ξ_χ(1 − s) = χ([𝔡]) ξ_{χ⁻¹}(s)` (`heckeClassXi_one_sub`). The trace dual
    `I^∨ = 𝔡⁻¹ I⁻¹` sends the summation class `c` to `[𝔡] c⁻¹`, so the root number is `χ` at the class of the
    different.
  - Conjugation `ξ_{χ⁻¹}(s̄) = conj ξ_χ(s)`, and the zero symmetry `ρ ↦ 1 − ρ̄` with multiplicities.
  - The class-sum representation is TauCeti's own (private) argument, made public.
- `S75/HeckeClassZeros.lean`: order one, the zeros in the open strip, the order `r₁ + r₂` of `L(·, χ)` at `0`, GRH
  putting the zeros on the line, and `ξ_χ′/ξ_χ`.
  - It also proves **`L(1, χ) ≠ 0` for quadratic `χ`** (`heckeLFunctionC_one_ne_zero_of_sq_eq_one`), which TauCeti
    lacks. The method is Landau's (1905), as in Mathlib's proof for Dirichlet characters.
  - `ζ_K(s) L(s, χ)` has the coefficients `Σ_{𝔟 | 𝔞} χ(𝔟) ≥ 0`, since at `𝔭ⁿ` they are `1 + ε + … + εⁿ`, `ε = ±1`.
    If `L(1, χ) = 0` the product is entire, and Mathlib's `LSeries_positive_of_differentiable_of_eqOn` makes it
    positive on the real line. But `ζ_K(−2) = 0`.
- `S75/HeckeClassRiesz.lean`: TauCeti's Riesz remainder of `χ` is
  `Σ_ρ m_ρ y^ρ/(ρ(1 − ρ)) + r₁ G(2,2)(y) + r₂ G(1,1)(y) + c + (r₁ + r₂)(1 + log y)` for `y ≥ 1`, by Mellin uniqueness,
  as TauCeti does it for `ζ_K` and for Dirichlet characters. The zero of `L(·, χ)` at `0` has order `r₁ + r₂`: every
  gamma pole at `0` meets a zero of `L`.
- `S75/ArchByPartsHecke.lean`: our archimedean side by parts (`hasSum_rieszArchConj_heckeRieszMain`), the conj-even
  form of §7.8 with `ζ_K`'s two towers of trivial zeros.
- `S75/ArchCompareHecke.lean`: two results.
  - **The constant `c`** (`finitePart_eq_of_logDeriv_zero_eq_neg_conj`):
    `c = −conj(L′/L(1, χ)) + n(γ + log 2π) − log |d_K|`, with `n = [K : ℚ]`.
    - It comes from `ξ_χ′/ξ_χ(0) = −conj ξ_χ′/ξ_χ(1)`.
    - Only `n = r₁ + 2r₂` enters, since `Γ_ℝ′/Γ_ℝ(1) + Γ_ℝ′/Γ_ℝ(2) = −(γ + log 2π) = Γ_ℂ′/Γ_ℂ(1)`.
  - **The match** (`dedekindArchSide_eq_neg_rieszArchConj_heckeRieszMain`).
    - It is `ζ_K`'s proof without the poles. Shifting by one index leaves `(r₁ + r₂)∫_0^∞ e^{−t/2} v`, which the zero
      of order `r₁ + r₂` at `0` absorbs. For `ζ_K` the same remainder was `û(0)`, the polar term.
    - The `u′(0)` term vanishes by the formula for `c`.
- `S75/HeckeClassExplicit.lean`: the pieces joined.
  - `ξ_χ′/ξ_χ(0) = −conj ξ_χ′/ξ_χ(1)` comes from TauCeti's `logDeriv_sub_conj_nhds_of_ne_zero`, in which the root
    number cancels.
  - Then route B′ (`hecke_rieszWeil`), the theorem, and positivity.

**PaperLib.** The scan is recorded in `docs/PAPERLIB-HECKE-SCAN-2026-12-06.md` (commit `91adefe646`).
- For every primitive ray class character, ramified ones included, PaperLib proves:
  - the continuation;
  - the functional equation, with root number a normalised Gauss sum and `Γ_ℝ(s + 1)` at the ramified real places;
  - order at most one;
  - an explicit formula in contour form (not Weil's form).
- There is no megatheorem and no axiom in its 53-module closure.
- It was not built. Its Lean CI does not run on `main`.
- Its pins are Lean v4.36.0 and TauCeti `d91980bd`; ours are v4.37.0-rc1 and `0ebf08ec`.
- A port of the continuation and the functional equation is estimated at 1–3 days.

**Ramified characters (built in §7.10).** These need the functional equation with `Γ_ℝ(s + 1)` at the real places in the
conductor and the Gauss-sum root number. There are two ways to get it:
- port PaperLib's chain;
- build Hecke's theta functional equation ourselves from TauCeti's Grössencharacter theta series.

The archimedean match would change only at the ramified real places, where the Dirichlet odd case (§7.8) is the
template. The owner chose the second; it is §7.10.

Classical: Hecke (1917, 1920) for the continuation and functional equation, with root number `χ([𝔡])` for an ideal
class character. Landau (1905) for the nonvanishing at `1`. Weil (1952) for the explicit formula. Lang, *Algebraic
Number Theory*, ch. XIII and XVII. Neukirch, ch. VII.

Our links reach two classical results:
- the standard archimedean term for every class group character;
- the constant `c`, the Hecke analogue of Davenport's `b(χ)` in §7.8.

Hecke also proved that the class of the different is a square, so `W(χ) = 1` for a quadratic `χ`; that is not
formalised here.

### 7.10 Built: ramified Hecke characters, our own functional equation (6 Dec 2026, night)

At the owner's request, after §7.9: build the functional equation for ramified characters ourselves, in our own
framework, rather than port PaperLib's chain. The construction sheet is `docs/S75-RAMIFIED-HECKE.md` (stages H1–H6
and a dated log).

**`exists_rayClassExplicitFormula`: Weil's explicit formula in PaperLib's shape for every primitive ray class
character `ψ ≠ 1`** of a number field `K`. Let the conductor be `𝔣 · ∞_S`, with `S` a set of real places. The four
sides are:
- the zeros of an entire completion `F` of order one, where on `Re s > 0`
  `F(s) = (|d_K| N𝔣)^{s/2} Γ_ℝ(s)^{r₁ − |S|} Γ_ℝ(s + 1)^{|S|} Γ_ℂ(s)^{r₂} L(s, ψ)`;
- no polar term;
- the archimedean term `rayArchSide (r₁ − |S|) |S| r₂ (log(|d_K| N𝔣))`;
- the prime side of `ψ` (TauCeti's `rieszCoeff`).

Under GRH for `ψ` (`HeckeGRH`, a hypothesis), `rayClass_weil_positivity` gives `W_ψ(u ⋆ ũ) ≥ 0`. For conductor `≠ 1`
the completion is `rayXi ψ`; for conductor one it is §7.9's `heckeClassXi`, so §7.9 is the case `S = ∅`, `𝔣 = 1`.

On the way, for every primitive `ψ` of conductor `≠ 1`:
- `L(s, ψ)` is entire (`heckeLFunctionC_eq_rayXi_mul`);
- the functional equation `rayXi ψ(1 − s) = W(ψ) conj rayXi ψ(s̄)` holds with `|W(ψ)| = 1` (`rayXi_one_sub`,
  `norm_rayRootNumber`);
- the completion and `W(ψ)` do not depend on the choices made to build them (`IsRayCompletion.unique`,
  `heckeXiRoot_eq_rayRootNumber`).

**Calibration at `K = ℚ`** (`S75/RayRootRat.lean`, 3eb2122). For a primitive Dirichlet character `χ ≠ 1` of
conductor `N`, with `ψ` its ray class character (TauCeti's `toPrimitiveRayClassCharacter`), every ray completion of
`ψ` is `N^{s/2}` times Mathlib's `completedLFunction χ`, and `W(ψ)` is Mathlib's `rootNumber χ = τ(χ)/(i^a √N)`
(`rayRootNumber_toPrimitiveRayClassCharacter`). The two constructions are independent: Mathlib's goes through
Hurwitz zeta functions, ours through TauCeti's Grössencharacter theta series and the parameter `y₀`. The proof
compares functional equations and uses that a ray completion has one root number.

For every modulus, `L(s, ψ) ≠ 0` on `Re s ≥ 1` (`heckeLFunctionC_ne_zero_of_one_le_re_of_entire`). For quadratic
`ψ`, Landau's argument of §7.9 goes through with `ψ(𝔭) = 0` at the primes of the modulus: the coefficients at `𝔭ⁿ`
are `1 + ε + ⋯ + εⁿ ≥ 0` with `ε ∈ {0, ±1}`.

**What was listed first** (§7.9's listing, 6 Dec 2026).
- TauCeti: no completion for ramified characters. Its building blocks are Grössencharacter theta series and Gauss
  sums, `Grossencharacter.ofRayClassCharacter`, `FEPairWithLevel` with `mellinKernelFEPair`, the Riesz remainder and
  boundary nonvanishing.
- Mathlib: the Euler product only.
- Our corpus and `morley-smith-formal`: particular fields only (S42, S69).

PaperLib's chain (`docs/PAPERLIB-HECKE-SCAN-2026-12-06.md`) was not used.

**The construction.** Nine files in `tau-track/TauTrack/S75/`, 4 945 lines. The analytic chain (H1–H4) works for
any Grössencharacter `χ` with conductor `𝔣`. The explicit-formula half (H5–H6) works for any gamma factor
`Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`. Ramified `ψ` is where the two halves meet.
- H1 `HeckeThetaInversion.lean` (a3be447): **theta inversion** for any integral `𝔞` coprime to `𝔣`,
  `θ_χ(𝔞, y) = covol(σ(𝔣𝔞))⁻¹ (−i)^{Tr p} N(y)^{−1/2} ∏ y_w^{−P_w} ∏ mult_w^{P_w} τ(χ, y₀) conj N(σ(y₀)^p) ·
  θ_{χ⁻¹}(J, y*)`, with `J = y₀⁻¹(𝔣𝔞𝔡)⁻¹` and `y*_w = (mult_w |y₀|_w)²/y_w`.
  - The auxiliary `y₀ ∈ 𝔣^∨` with `y₀𝔣𝔡 + 𝔣 = 1` always exists.
  - Route: split `𝔞` into cosets mod `𝔣𝔞`, apply shifted Poisson summation read through the trace dual, and collapse
    the finite Fourier sum to the Gauss sum `τ(χ, y₀)`.
- H3 `HeckeUnfolding.lean` (0e86bfc): **unfolding**. The unit-orbit parametrisation of the cone turns the integral
  of the centred kernel into
  `(|d_K| N𝔣)^{s/2} ∏_real Γ_ℝ(s + P_w) ∏_complex Γ_ℂ(s + P_w/2) · χ_u(J) · L_{[J]⁻¹}(s)`; the powers of `2`
  cancel exactly.
- H4a `HeckeRayClassSum.lean` (f856a25): **the class sum**.
  - Every class has representatives prime to `𝔣`, and the class sum has Mellin transform
    `mellinConst χ s · L(s, χ_u)`.
  - For primitive `ψ`: `P_w = 1` exactly on `S`, the polar flag `ε` is `1` exactly at conductor one, and the gamma
    factor is `rayGammaFactor (r₁ − |S|) |S| r₂ (|d_K| N𝔣)`.
- H2 `HeckeKernelFE.lean` (fbe910d): **the kernel pair**. `K_χ(𝔞, 1/u) = W u^k K_{χ⁻¹}(J, u)` on the same
  fundamental domain at level `1`, with `k = 1/2 + Tr p/n`, `W = (−i)^{Tr p} τ(χ, y₀) conj N(y₀^p)/(√N𝔣 |N(y₀^p)|)`
  and `|W| = 1`. It is packaged as TauCeti's `FEPairWithLevel` (`heckeKernelFEPair`), whose `Λ` is entire of order
  one when `ε(χ) = 0`.
- H4b `HeckeRayXi.lean` (69eb4e6, ab0a123): **the completion**.
  - `rayXi ψ` is the class sum of H2's pairs, with one `y₀`.
  - It equals the gamma factor times `L(s, ψ)` on `Re s > 1`.
  - `isRayCompletion_rayXi`; independence of the choices.
- H6 interface `RayExplicit.lean` (1a36b9e): `IsRayCompletion ψ e o c₂ Q F` lists what a completion must satisfy.
  - `L` is entire and is its Dirichlet series.
  - `F` is entire of order one, and `F = Q^{s/2} Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂} L` on `Re s > 0`.
  - `F(1 − s) = W conj F(s̄)` with `W ≠ 0`.
  - From these alone follow the strip, the zero symmetry, `F′/F` at `0` and `1`, the finite part, the Riesz
    identity, the explicit formula and positivity.
  - Witness at conductor one: `isRayCompletion_heckeClassXi`.
- H5–H6 pieces:
  - `ArchRay.lean` (5fecd89): the archimedean side for any `(e, o, c₂, A)`, with three towers: `G(2,2)` at the `e`
    places, `G(1,2)` at the `o` places, `G(1,1)` at the `c₂` places. The finite part is
    `c = −κ̄ + (e + o + 2c₂)(γ + log 2π) − A`, and the zero at `0` has order `e + c₂`.
  - `RayRiesz.lean` (82c1a91): the Riesz identity
    `R_ψ(y) = Σ_ρ m_ρ y^ρ/(ρ(1 − ρ)) + e G(2,2) + o G(1,2) + c₂ G(1,1) + c + (e + c₂)(1 + log y)`.
  - `RayNonvanishing.lean` (22b55fd): the nonvanishing on `Re s ≥ 1`.

**Two points of structure.**
- *The ramified real places need no shift.* `Γ_ℝ(s + 1)` has no pole at `s = 0`, so these places add the tower
  `G(1,2)` and nothing at `0`. The zero of `L(·, ψ)` at `0` has order `e + c₂ = r₁ − |S| + r₂`, not `r₁ + r₂`. The odd
  Dirichlet case of §7.8 is the instance `K = ℚ`, `e = 0`, `o = 1`. In the finite part only `e + o + 2c₂ = n`
  enters, as in §7.9.
- *The root number does not depend on the class.* The dual ideal of the representative `𝔞_c` is
  `J_c = (y₀𝔣𝔡𝔞_c)⁻¹`, so `J_c 𝔞_c = (y₀𝔣𝔡)⁻¹` for every class `c`. The class factor
  `χ_u(𝔞_c)⁻¹ conj χ_u(J_c)` is therefore `ψ(y₀𝔣𝔡)` for all `c`. Summing H2's pairs over the classes gives one
  functional equation with `W(ψ) = W(χ, y₀) · ψ(y₀𝔣𝔡)`. With `y₀ = 1` at conductor one the last factor is `χ([𝔡])`,
  §7.9's root number; that case is proved through `heckeClassXi`.

Classical sources:
- Hecke (1918, 1920): Grössencharaktere, the theta functional equation, the continuation and functional equation of
  `L(s, ψ)` with root number a normalised Gauss sum.
- Tate (1950): the same by adelic Fourier analysis.
- Neukirch, *Algebraic Number Theory*, ch. VII §8; Lang, *Algebraic Number Theory*, ch. XIII–XIV.
- Landau (1905): nonvanishing at `1`.
- Weil (1952): the explicit formula.

Our links reach these classical results:
- Hecke's functional equation for every primitive ray class character, with `Γ_ℝ(s + 1)` at the ramified real places
  and the Gauss-sum root number of modulus one;
- the standard archimedean term of the explicit formula in the ramified case;
- the constant `c`, the analogue of Davenport's `b(χ)` (§7.8) for ray class characters.

Proposals for the owner, not started: non-zero infinity type (the archimedean match for `Γ_ℂ(s + k/2)`, after which
the Hecke `L`-functions of CM elliptic curves such as `L(E_i, s)` would be instances; H1–H4 already allow it), and
`W(ψ) = 1` for quadratic `ψ`.

### 7.11 Link B1: the Tate part of the central object (6 Dec 2026, night; 1b6f30b)

`S75/TateFactorGauss.lean` joins S62's central object to §7.7. S62 writes
`L(H²(E_i × E_i)/ℚ(i), s) = ζ_{ℚ(i)}(s − 1)⁴ · L(ψ, s) L(ψ̄, s)` by ideals (`LH2Gauss_eq`), with a pole of order
`r = rank NS(E_i × E_i) = 4` at `s = 2` (`tate_EiEi_ideals`, `finrank_galoisInv_splitPrimes`).

- `ExplicitFormulaFor.twist` (`S75/ExplicitFormula.lean`): the Tate twist of any explicit formula. Testing against
  `u(x)eʲˣ` moves the zeros to `ρ + j`, and the prime coefficients become `a(m)mʲ` and `b(m)m⁻ʲ`. §7.4's
  `zetaExplicitFormula_twist` is now its instance at `ζ`.
- `normCoeff_vonMangoldt_gauss` (moved to `S75/KurodaPrimeSide.lean`, §7.12): `Σ_{N𝔞 = n} Λ(𝔞) = Λ(n)(1 + χ₋₄(n))`
  over `ℤ[i]`. From S62's
  `ζ_{ℚ(i)} = ζ · L(χ₋₄)` (`dedekindZeta_gaussian`) by logarithmic derivatives on `Re s > 1`
  and Mathlib's uniqueness of Dirichlet coefficients. Prime by prime: a split
  `p` has two ideals of norm `p`, giving `2 log p`; an inert `p` has none of norm `p` and one of norm `p²`, giving
  `Λ(p²)(1 + 1) = 2 log p`; and `2` has one of norm `2`, giving `log 2`.
- `tatePart_explicitFormula`: for every `u ∈ C²_c`,

  `r Σ_ρ m_ρ û(ρ + 1) = r (û(1) + û(2) + arch_{ℚ(i)}(u eˣ) − Σ_m m^{−1/2}(mΛ(m)(1 + χ₋₄(m)) u(log m) + …))`,

  the sum over the zeros of `ξ_{ℚ(i)}`. The polar term `r(û(1) + û(2))` is the pole of order `r` at `s = 2` and its
  mirror at `s = 1`: in Weil's formula Tate's multiplicity is the coefficient of the polar term.

Classical links reached: Dedekind's factorisation `ζ_{ℚ(i)} = ζ L(χ₋₄)` and the decomposition law in `ℤ[i]` (Fermat,
Gauss), read as an identity of prime sides; Weil (1952) for `ζ_{ℚ(i)}(s − 1)`; and Tate's conjecture on the order of
the pole, which S62 proves for `E_i × E_i`, appearing as the multiplicity `r` of the polar term.

Not covered: the factor `L(ψ, s)²`. Here `ψ` has infinity type `≠ 0` (weight 3, `Γ_ℂ(s + 1)`), and §7.10's archimedean
match covers `Γ_ℝ(s)`, `Γ_ℝ(s + 1)` and `Γ_ℂ(s)` only. With that extension (proposal 1 of §8, non-zero infinity type),
the explicit formula of the whole central object would be the sum of the two formulas, by `sum_primeSide`.

### 7.12 Link B2: Dirichlet, ideal class and ray class are one formula (6 Dec 2026, night)

Three files join §7.8–§7.10 to each other and to S42 and S71.

**Dirichlet from ray class** (`S75/RayDirichletExplicit.lean`, ab3ee66). §7.10 already recovered §7.9 at conductor `1`
(`heckeClassExplicitFormula_of_isRayCompletion`). At `K = ℚ`, with `ψ` the ray class character of a primitive
Dirichlet character `χ ≠ 1`:
- TauCeti's entire completion of the Dirichlet card is `N^{s/2}Λ(χ, s)`, which is every ray completion of `ψ`
  (`dirichletData_entireCompletion`, with the calibration's `eq_completedLFunction_of_isRayCompletion`);
- the ray archimedean term is the Dirichlet one, by parity (`rayArchSide_rat`);
- `Σ_{N𝔞 = n} ψ(𝔞)Λ(𝔞) = χ(n)Λ(n)` (`rieszCoeff_toPrimitiveRayClassCharacter`), from `L(ψ, s) = L(χ, s)` by
  logarithmic derivatives and uniqueness of Dirichlet coefficients;
- so `DirichletExplicitFormula χ` follows from the ray class formula (`dirichletExplicitFormula_of_rayClass`). The
  three formulas of §7.8–§7.10 are one formula, read at `K = ℚ`, at conductor `1`, and in general.

**S42's Epstein class `L`-functions** (`S75/ClassEpsteinLink.lean`, dead4b9). S42 continued `L(s, χ)` for class group
characters of imaginary quadratic fields as `Σ_c χ(c)ζ(s, c)`, each `ζ(s, c)` an Epstein zeta function
(`S42.classL`, 25 Nov). For `χ ≠ 1`:
- `classL_eq_heckeLFunctionC`: it is TauCeti's Hecke `L`-function off `s = 1` (the same Dirichlet series on
  `Re s > 1`, both analytic on the connected set `ℂ ∖ {1}`);
- `heckeClassXi_eq_zero_iff_classL`, `analyticOrderNatAt_heckeClassXi_eq_classL`: the zeros of `ξ_χ` are the zeros of
  S42's `L(s, χ)` in the critical strip, with the same multiplicities;
- `heckeClassExplicitFormula_classL`: §7.9's formula as a sum over the zeros of S42's `L(s, χ)`.

**Prime sides and Kuroda** (`S75/KurodaPrimeSide.lean`, 159d3b8). The explicit formula is additive in `−L′/L`, so
where `ζ_K` is a product of Dirichlet `L`-functions, the prime side of §7.7 is the sum of those of §7.8:
- `Σ_{N𝔞 = n} Λ(𝔞) = Λ(n) Σ_χ χ(n)` for `ℚ(i)`, `ℚ(ρ)` and `ℚ(ζ₁₂)` (`normCoeff_vonMangoldt_gauss`, `_eisenstein`,
  `_twelve`), from the corpus factorisations `dedekindZeta_gaussian`, `dedekindZeta_eisenstein`,
  `dedekindZeta_twelve`; the generic step is `normCoeff_vonMangoldt_eq`;
- `dedekindExplicitFormula_twelve`: §7.7's formula for `ζ_{ℚ(ζ₁₂)}` with coefficients
  `Λ(m)(1 + χ₋₄(m) + χ₋₃(m) + χ₁₂(m))`, the characters proved real (`conj_chiTwelve_apply`);
- `kuroda_primeSide`: `Λ_{ℚ(ζ₁₂)} + 2Λ = Λ_{ℚ(i)} + Λ_{ℚ(ρ)} + Λ(1 + χ₁₂)`, Kuroda's
  `ζ_K ζ² = ζ_{K₁}ζ_{K₂}ζ_{K₃}` at the prime sides, the last term that of `ζ_{ℚ(√3)} = ζ L(χ₁₂)`. It is the additive
  form, at `χ = 1`, of the group-ring relation `2 + Σ_g g = Σ_j (1 + σⱼ)` in `ℤ[V₄]` behind S71's
  `sq_mul_restrQ_eq`.

S71's splitting for `χ ≠ 1` is multiplicative in the character: `χ²` is a product of two characters pulled back from
`ℚ(i)` and `ℚ(ρ)`. That identity concerns the one Hecke character `χ²` of `ℚ(ζ₁₂)`, not a product of `L`-functions, so
it has no additive form in the explicit formula. Its `L`-function enters only through `L(χ², s)` over `ℚ(ζ₁₂)`. For
`ψ` of S69 this needs non-zero infinity type (proposal in §8).

**Zero sides for `ℚ(ζ₁₂)`** (`S75/TwelveZeros.lean`, 03249c1). With the prime sides added, the archimedean and polar
terms add too, so the zero sides do:
- `rayArchSide_complex`: one complex place is one even and one odd real place,
  `rayArchKernel e o (c₂ + 1) = rayArchKernel (e + 1) (o + 1) c₂`. This is `Γ_ℂ(s) = Γ_ℝ(s)Γ_ℝ(s + 1)` in the
  kernels, by the digamma duplication formula (`gammaArchKernel_one_zero`, from Mathlib's `Complex.digamma_two_mul`);
- `discr_twelve`: `d_{ℚ(ζ₁₂)} = 144`, from Mathlib's `IsCyclotomicExtension.Rat.discr` (all cyclotomic fields). The
  corpus already had it as S69's `discr_Kz` (`S69/CycloTwelve.lean`). An earlier draft of this section said the
  discriminant was absent; that was wrong, and a `git grep` of morley-smith-formal at origin/main found it;
- `chiTwelve_isPrimitive`, `chiTwelve_even`: `χ₁₂ = χ₋₄χ₋₃` is primitive of conductor `12` and even;
- `dedekindArchSide_twelve`: the archimedean term of `ζ_{ℚ(ζ₁₂)}` is the sum of those of `ζ`, `L(χ₋₄)`, `L(χ₋₃)` and
  `L(χ₁₂)`, from `|d_K| = 144 = 1·4·3·12` and the parities;
- `zeroSide_twelve`: **as Weil distributions, the zeros of `ξ_{ℚ(ζ₁₂)}` are the zeros of `ξ`, `ξ(χ₋₄)`, `ξ(χ₋₃)` and
  `ξ(χ₁₂)`, with multiplicity.** The proof subtracts the four explicit formulas (§7.7, §7.8) from
  `dedekindExplicitFormula_twelve` and uses nothing about the zeros themselves.

Classical links reached: the explicit formula for `L(s, χ)` as the case `K = ℚ` of Hecke's (Weil 1952 treats both);
the class group `L`-functions of imaginary quadratic fields as combinations of Epstein zeta functions (Dirichlet,
Hecke), in the explicit formula; Dedekind's `ζ_K = Π_χ L(s, χ)` for abelian fields (Dirichlet, Dedekind) and Kuroda's
relation (1950), both at the level of prime sides.

### 7.13 Link B4: Hecke's theta inversion is the Weil `S` of a lattice (6 Dec 2026, night; 0eb3e18)

S76 (`Braiding/LatticeTheta.lean`, main session, imported and not edited) proves that the theta vector
`Θ_L = (θ_a)_{a ∈ A_L}` of an even lattice transforms under `τ ↦ −1/τ` by the Weil operator of its discriminant form:
`Θ_L(−1/τ) = (−i)^k τ^k S Θ_L(τ)` (`thetaVec_S_smul`). §7.10 proves Hecke's theta inversion for every
Größencharakter (`heckeTheta_inv`). `S75/HeckeWeilS.lean` reads the second as the first, at the trivial character of
an imaginary quadratic field `K`.

- **The lattice.** In Mathlib's Euclidean model of the mixed space, `𝓞_K` is not integral (for `ℤ[ρ]`,
  `⟨1, ρ⟩ = −1/2`). Its scaling `L = √2 · 𝓞_K` carries the trace form `Tr(a b̄)` and is even, `‖√2 a‖² = 2N(a)`
  (`isEven_sqrtTwoLattice`). Its covolume is `√|d_K|`, so `|A_L| = |d_K|` (`covolume_sqrtTwoLattice`,
  `card_discriminantGroup_sqrtTwoLattice`, through TauCeti's `IsIntegral.covolume_eq_sqrt_card_discriminantGroup`).
  For `ℚ(i)`, `L = A₁ ⊕ A₁`; for `ℚ(ρ)`, `L = A₂`, whose discriminant form is S76's `A₂` braiding.
- **The theta series.** `θ_L(is/2) = θ(𝓞_K, s)`, Hecke's theta series of the unit ideal, for every number field
  (`thetaSeries_sqrtTwoLattice`).
- **Two inversions.** Hecke's at `χ = 1`, `𝔞 = 1`: `θ(𝓞_K, y) = 2^{r₂}|d_K|^{−1/2}N(y)^{−1/2}θ(𝔡⁻¹, 4/y)`
  (`latticeTheta_one_inv`). The `0`-row of S76's: `θ_L(−1/τ) = (−i)^k τ^k |A_L|^{−1/2} Σ_a θ_a(τ)`
  (`thetaSeries_S_smul_eq_sum`). The point `S·(is/2)` is `i(4/s)/2`, so both inversions start from `θ(𝓞_K, 4/s)`.
- **The comparison.** `Σ_{a ∈ A_L} θ_a(is/2) = θ(𝔡⁻¹, s)` (`sum_thetaVec_eq_latticeTheta_dualOne`), and so
  `θ_{L^∨}(is/2) = θ(𝔡⁻¹, s)` (`thetaSeries_dual_sqrtTwoLattice`, by TauCeti's
  `IsIntegral.thetaSeries_dual_eq_sum`). The discriminant cosets of `√2 · 𝓞_K` assemble to Hecke's theta series of
  the inverse different. The proof never
  computes the dual lattice: the identification comes out of the two inversion formulas. (As lattices,
  `L^∨ = √2 · 𝔡⁻¹`, the trace dual; that set equality is not needed and is not formalised.)

Classical links reached: Hecke's theta inversion (1920), behind the functional equation of `ζ_K`, as the `S`-matrix of
Weil's representation (1964) for the norm form; the inverse different as the trace dual of `𝓞_K` (Dedekind); the
discriminant form of the norm form of `𝓞_K` has order `|d_K|`, the level of the weight-one theta series of `K`.

### 7.14 Consolidation A3: one completion of a class group `L`-function (6 Dec 2026, night; cd35002)

S42 and §7.9 each complete `L(s, χ)` for a class group character `χ ≠ 1` of an imaginary quadratic field, and each
prove a functional equation.
- S42 completes class by class through Epstein zeta functions:
  `ξ(s, χ) = Σ_c χ(c)(√|d_K| / 2)^s π^{−s} Γ(s) ζ(s, c)` (`completedClassL`).
  It proves `ξ(1 − s, χ) = ξ(s, χ)` from the planar rotation of each ideal lattice: in rank two the dual lattice is
  the lattice turned by a right angle and rescaled.
- §7.9 completes through TauCeti's partial zeta functions, `ξ_χ = |d_K|^{s/2} Γ_ℂ(s) L(s, χ)`.
  It proves Hecke's `ξ_χ(1 − s) = W(χ) ξ_{χ⁻¹}(s)` with `W(χ) = χ([𝔡_K])`.

`S75/ClassEpsteinLink.lean` joins them:
- `classGammaFactor_eq_two_mul`, `heckeClassXi_eq_two_mul_completedClassL`: `ξ_χ = 2 ξ(·, χ)` off `s = 0, 1`. The `2`
  is the one in `Γ_ℂ(s) = 2(2π)^{−s} Γ(s)`. The proof is the identity theorem on `ℂ ∖ {0, 1}`, starting from
  `Re s > 1`.
- `heckeClassXi_one_sub_eq`: S42's equation holds for `ξ_χ` at every `s`, `ξ_χ(1 − s) = ξ_χ(s)`.
- `heckeClassRootNumber_mul_heckeClassXi_inv`: `W(χ) ξ_{χ⁻¹} = ξ_χ`, so the two functional equations are one.

Classically `W(χ) = 1` here, since the different of a quadratic field is `(√d_K)`, which is principal. From the
comparison this needs `ξ_{χ⁻¹} = ξ_χ`, that is `ζ(s, c̄) = ζ(s, c)` together with `c̄ = c⁻¹`. Both come from complex
conjugation of ideals, which is not formalised here.

Other near-duplicates met on the way, restated rather than deleted:
- B4's `nrComplexPlaces_eq_one` is now S41's.
- `discr_twelve` (§7.12) names S69's `discr_Kz` as its case `K = CyclotomicField 12 ℚ`. S69's file is not a module,
  so S75's files cannot import it.
- S62's `IdealSum.lean` is used as it stands by B1 (§7.11), with no second copy.
- Joining S69's Rankin–Selberg functional equation to §7.10's is link B3 (§8 item 5).

## 8. Open items and questions for the owner

1. T5 is done: E1 in both forms for every `L`-function of the table at the head of §7. The path there: E1 found in
   PaperLib (§7.1); the owner chose C, cite and build (§7.3); then our own route B′ (§7.5) and PaperLib's archimedean
   form derived from ours (§7.6–§7.10), so E1 is no longer a cited input. Proposals awaiting the owner's choice:
   - `ζ(E, s)` (§7.3 (c));
   - the converse, Bombieri's direction (§7.3 (d));
   - non-zero infinity type for §7.10, after which the Hecke `L`-functions of CM elliptic curves are instances;
   - `W(ψ) = 1` for quadratic `ψ` (§7.10).
2. §6.4: done for `E_i × E_i` (a61e875). Proposal: `E_ρ × E_ρ`, which needs a `ℤ[ρ]` CM action on `y² = x³ + 1`
   (§6.4).
3. T1 remainders: done (§9, 54478ef).
4. `docs/REVIEW-2026-12-04.md` still lists F7 as open (§3.3); this account records the fix. Whether to annotate the
   review is the owner's call.
5. **Link B3, proposal: S69's functional equation as input to an explicit formula for `L(P)`** (6 Dec 2026). The
   brief asked for the formula only if the analytic inputs were already there. They are not all there, so this is a
   proposal. In the unitary normalisation `F(s) = Λ_ψ(s + 3/2)`, with `Λ_ψ = completedRS` (S69, `PsiLSeries`):
   - *In the corpus.* `F` is entire (`differentiable_completedRS`). `F(1 − s) = −F(s)` (`completedRS_four_sub`), and
     `F` is real on `ℝ` (`completedRSbar_eq`), so `F(1 − s) = −conj F(s̄)`: the shape of `IsRayCompletion` with
     `W = −1`. `F` completes `Σ_𝔞 ψ(𝔞)N𝔞^{−s−3/2}` over `ℤ[ζ₁₂]` with gamma factor
     `20736^{s/2}Γ_ℂ(s + 3/2)Γ_ℂ(s + 1/2)` up to a constant (`completedRS_eq_psi`), and `F ≢ 0`.
   - *(a) Order one, and the key glue.* S75's own `HeckeRayXi` already proves Hecke's completion for every TauCeti
     `Grossencharacter` `χ` with `ε(χ) = 0`, any infinity type: `heckeXi χ d` is entire of order one
     (`orderLE_heckeXi`) with `Ξ_χ(1 − s) = W(χ) conj Ξ_χ(s̄)` (`heckeXi_one_sub`). `ε(χ) = 0` holds when the finite
     conductor is non-trivial (TauCeti's `heckeEpsilon_def`), as for `ψ` (`N𝔣 = 144`). The step missing is to
     **present S69's `ψ` as a `Grossencharacter` of `ℚ(ζ₁₂)`**: an idele class character whose ideal shadow is
     `psiHom`, built with TauCeti's `compatibility` (Hecke's unit relation) and
     `exists_grossencharacter_iff_isAlgebraic`. Then `Λ_ψ` and `heckeXi` complete the same Dirichlet series and agree. A second route to order one alone:
     S69's `shimuraFEPair` is a strong `WeakFEPair`, and TauCeti's `IsStrongFEPair.orderLE_Λ` needs `exp(−c u^α)`
     decay of both theta kernels, where S69 proves decay faster than every power (`isBigO_shimuraTheta`).
   - *(b) The zeros in the open strip.* The engine (`zeroSide_eq_of_riesz_conj`, and `F(0), F(1) ≠ 0` for the
     Riesz weights `1/(ρ(1 − ρ))`) needs `L(ψ_u, s) ≠ 0` on `Re s = 1`, Hecke's non-vanishing (1920). The classical
     proof is the 3–4–1 inequality with `ζ_K`, `L(ψ)` and `L(ψ²)`. With ψ² presented as in (a), `L(ψ², s)` is entire
     by the same `heckeXi`, so what remains is the 3–4–1 step for unitary weights. TauCeti's
     `threeFourOne_re_neg_logDeriv_LSeries_nonneg` and its non-vanishing (`LFunctions/Hecke/Nonvanishing.lean`) are
     stated for ray class characters. S71's `sq_mul_restrQ_eq` holds for every ideal hom of `ℤ[ζ₁₂]`, `ψ` included.
     TauCeti's `LFunctions/Grossencharacter/` was listed at the pin 0ebf08ec8a and at upstream main 1d5eabdc0c on
     6 Dec 2026. It has the groundwork (`Theta`, `Harmonic`, `MellinKernel/{Basic, Principal}`, `GaussSum`, `Inverse`,
     `Conductor`, `Compatibility`, `FiniteCharacter`, `Basic`; upstream also `Conjugate`) and no functional equation.
     Ours is S75's. No corpus file proves `L(ψ, s) ≠ 0` on `Re s = 1`: grep of tau-track S62, S69, S71, Zeta12 and
     morley-smith-formal origin/main, 6 Dec 2026.
   - *(c) The prime side.* `−L′/L(ψ_u, s) = Σ_𝔞 ψ_u(𝔞)Λ(𝔞)N𝔞^{−s}` on `Re s > 1`. `psiHom` is a monoid hom on ideals,
     so this is TauCeti's `logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform` with
     `vonMangoldt_ofMultiplicativeIdealWeight` (`EulerProduct/Logarithm/VonMangoldtCoeff.lean`) for `ψ_u = ψ/N^{3/2}`.
     Glue.
   - *(d) The archimedean term.* Riesz corrections and the Fourier-side match for `Γ_ℂ(s + 1/2)` and
     `Γ_ℂ(s + 3/2)`. Their poles `−1/2 − n`, `−3/2 − n` miss `0`, so, as for the odd places of §7.10, there is no
     origin term. This is item 1's "non-zero infinity type".
   - *(e) The Dirichlet side on `Re t > 5/2`.* S69 has the gamma identity on `Re t > 7/2`. Analytic continuation.
     Glue.

   With (a)–(e), §7.10's chain gives `ExplicitFormulaFor F 0 (arch of Γ_ℂ(s + 1/2)Γ_ℂ(s + 3/2), log 20736)` with prime
   coefficients `Σ_{N𝔞 = n} ψ_u(𝔞)Λ(𝔞)`. Then, by `sum_primeSide`, the formula for the whole central object
   (§7.11). Suggested order: the presentation of `ψ` in (a) first, since it also gives the functional equation in
   S75's own form; then (c) and (e); then (d), shared with item 1; then the 3–4–1 step of (b). The choice is the
   owner's.
6. R2 (§10.6): the explicit formula for `L(f₂ ⊗ χ_D, s)` itself, which needs `L(f₂ ⊗ χ_D, 11/2) ≠ 0`; the
   Euler factor at `2` as a term of the ray's formula; Waldspurger, not asked for.

## 9. Point 3: the singular fibres and `LG(N, 2N)` over every `𝔽_{pⁿ}` (done, 54478ef)

`S75/BadFibre.lean`.

- **A correction to §4.** The count of a singular fibre over any finite field is in TauCeti:
  `SingularPointCount.lean` (`frobeniusTrace_eq_one_of_splits`, `frobeniusTrace_eq_neg_one_of_not_splits`,
  `frobeniusTrace_eq_zero_of_c₄_eq_zero`), with `NodePolynomial.lean`. The T1 listing grepped `localPolynomial` and
  `HasMultiplicativeReduction` but not the point-count files; `ls` of TauCeti's `EllipticCurve/` shows both. The
  docstring of `Hub/HasseWeilZeta.lean` is corrected in 54478ef. What was missing is the tower `𝔽_q ⊂ 𝔽_{qⁿ}`.
- `splits_map_iff_two_dvd_finrank`: a quadratic with no root in `K` splits over a finite `L ⊇ K` iff `2 ∣ [L : K]`
  (Mathlib's `Polynomial.Irreducible.natDegree_dvd_finrank` one way; the other way embeds `AdjoinRoot f` into `L` by
  `FiniteField.nonempty_algHom_of_finrank_dvd`).
- **`frobeniusTrace_baseChange_of_Δ_eq_zero`: a singular cubic over `𝔽_q` has trace `a_qⁿ` over `𝔽_{qⁿ}`**: a split
  node stays split (`1`), a cusp stays a cusp (`0`), a nonsplit node splits exactly over the even-degree extensions
  (`(−1)ⁿ`).
- `modelWitt_of_dvd`: at `p ∣ Δ` the model Witt vector is `[1] + [p] − [a_p]`; `pointCount_baseChange_of_dvd`:
  `#(E mod p)(𝔽_{pⁿ}) = pⁿ + 1 − a_pⁿ`.
- **`logDeriv_hasseWeilZeta_pow`: `(ζ_{−x} ⋆ ∂_p ζ_E)(pⁿ) = #(E mod p)(𝔽_{pⁿ})` at every prime and every `n ≥ 1`.**
  So T1's `ζ(E, s)` is the zeta function of the projective Weierstrass scheme over `ℤ`, singular fibres included.
- Instances: `pointCount_curve32Int_two` (cusp, `2ⁿ + 1`), `pointCount_curve27a3_three` (cusp, `3ⁿ + 1`),
  `pointCount_curve11a2_eleven` (split node, `11ⁿ`).

`S75/LagrangianFq.lean` (written by a subagent, reviewed and checked here).

- `omegaFq`, the form `x · Jy` on `K^{N ⊕ N}` over any commutative ring; it is `Siegel.omegaMod` over `ℤ/m` by `rfl`.
- `finrank_orthFq`: `dim W^⊥ = 2N − dim W`. This comes from Mathlib's `finrank_orthogonal` for the nondegenerate form,
  in place of Dickson's character sum over `ℤ/p`.
- `natCard_isoFrameFq`: `#{isotropic k-frames} = ∏_{i<k} (q^{2N−i} − q^i)`.
- **`natCard_lagrangianSubFq`: `#LG(N, 2N)(𝔽_q) = ∏_{k=1}^N (q^k + 1)`** for any finite field, and
  `natCard_lagrangianSubFq_eq_sum` gives `Σ_S q^{ΣS}`.
- `lagrangianSubFq_zmod`: the type is `Siegel.LagrangianSub` by `rfl`.
- **`logDeriv_arithmeticZeta_lagrangianFq`: `(ζ_{LG}⁻¹ ⋆ ∂_p ζ_{LG})(pᵐ) = #LG(N, 2N)(𝔽_{pᵐ})` for every `m ≥ 1`**,
  for the family of `arithmeticZeta_lagrangian`.

Classical: the group of nonsingular points of a singular cubic and the bad Euler factors (Silverman *AEC* III.2.5,
VII.5); Dickson (1901) for the isotropic frames; the Bruhat decomposition (Chevalley, 1955) for the cells of `LG`.

## 10. R2: Weil's explicit formula for `L(f₂, s)`, its twists, and the Shimura rays (7 Dec 2026)

Brief from S76, 7 Dec 2026. The owner had remarked that the ray work offers room to grow. `f₂ = η⁸(z)η⁸(2z)Θ_{D₄}`
is the newform of level `2` and weight `10` (S73, `LevelTwoNewform`). Its coefficients are S76's `aLift`, with
`a_p = λ_p` at odd `p` (`Braiding/LevelTwoJoint`). The Shimura rays `Σ_m b(tm²)m^{−s}` of the cube `P₄` are S76's
(`Braiding/ShimuraRayJoint`). Files in `tau-track/TauTrack/S75/`, standard axioms throughout:
`RieszWeil` (closed-strip step), `CuspExplicit`, `LevelTwoVonMangoldt`, `LevelTwoExplicit` (6de1b31); `TwistFricke`
(6225173); `ShimuraRayExplicit` (77813e5).

### 10.1 What exists (listed 7 Dec 2026)

- **Ours.** S73's `frickeCompletedL_f2_ten_sub`: `Λ₂(10 − s) = Λ₂(s)` for `Λ₂(s) = 2^{s/2}(2π)^{−s}Γ(s)L(f₂, s)`.
  S76's Euler product and ray identity `LSeries_ray_P4Z_eq`, and `cubeSum_P4Z_class_seven`. §7's
  `ExplicitFormulaFor`, `dirichletExplicitFormula` and the Tate twist `bilatFourier_mul_exp`.
- **TauCeti, pin 0ebf08ec8a.**
  - `CuspForm.twist` (`ModularForms/Twist/Basic`) and `Newform.primitiveTwist` (`Newforms/Twist`).
  - `frickeCompletedL`, with `frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul`: a Fricke eigenvalue
    gives a functional equation.
  - Atkin–Li's pseudo-eigenvalue of a fixed newform at an exact divisor (`AtkinLehner/PseudoEigenvalue`).
  - **No Fricke eigenvalue of a twist.** Grep of `fricke|atkin|rootNumber|completedL` in `ModularForms/Twist/*.lean`
    and `Newforms/Twist.lean` finds only the Atkin–Li citation; `Newforms/QuadraticSelfTwist.lean` has none.
- **Corpus.** No twisted Fricke identity in weight `10`. Grep of `tau-track/TauTrack` and of morley-smith-formal
  at origin/main (2aadd4e) for `Atkin.?Li`, `twist.*fricke` and `fricke.*twist` finds only
  `HeckeCharacters/GaussPsiL`, which is weight one at level `16`.
- **Mathlib.** `IsPrimitive.fourierTransform_eq_inv_mul_gaussSum` (the twist as a Gauss-sum average of translates);
  `ZMod.χ₈`.

### 10.2 Stage 1: the explicit formula for `L(f₂, s)` (6de1b31)

`CuspExplicit` proves Weil's explicit formula for every entire `F(s) = Q^{s/2}Γ_ℂ(s + μ)L(s)` from a short list
of inputs (`IsCuspCompletion μ Q a F`):
- `F` entire of order one with `F(1 − s) = W F(s)`;
- `F(1) ≠ 0`, and `F ≠ 0` on `Re s > 1`;
- `F′/F = (log Q)/2 + Γ_ℂ′/Γ_ℂ(s + μ) − Σ a(n)n^{−s}` there.

No zero-free region on `Re s = 1` is assumed: `RieszWeil` now takes zeros in the closed strip
(`zeroSide_eq_of_riesz_of_Icc`), and only `F(0)F(1) ≠ 0` is needed for the Riesz kernel. The archimedean kernel is
`log Q − 2 log 2π + K_{1,μ}(r)`; the constants close by Gauss's series for `ψ(μ) + ψ(μ + 1)`.

`LevelTwoExplicit` checks the inputs for `F2(s) = Λ₂(s + 9/2)`, so `μ = 9/2` and `Q = 2`.
- **Order one**: Mathlib's strong FE pair for a cusp form. `f₂(it)` decays like `e^{−2πt}`, and the dual kernel is
  `−f₂(iu/2)/32` by S73's Fricke identity.
- **Positivity on the imaginary axis**: `f₂(it) = (Re η(it))⁸(Re η(2it))⁸Θ_{D₄}(it) > 0`. S62's positivity lemma
  then gives `L(f₂, x) > 0` for real `x > 0` (`L_f2_ofReal_pos`). In particular `F2(1) ≠ 0` and **the central
  value `L(f₂, 5) > 0`** (`L_f2_five_pos`). S73 used this for `analyticRank newformF2 = 0`.
- **The log-derivative**: `L(f₂, w) = Σ a(n)n^{−w}` on `Re w > 11/2`, by the identity theorem from TauCeti's
  `Re w > 6`. The Euler product keeps it nonzero there.
  - `−L′/L = Σ Λ_{f₂}(n)n^{−w}` with `Λ_{f₂} = g ⋆ D_log a` (`LevelTwoVonMangoldt`). Here `g` is the inverse of `a`,
    with Bell series `1 − a_pX + c_pX²`: `c_2 = 0`, `c_p = p⁹`.
  - `Λ_{f₂}(p^e) = log p · (α_p^e + β_p^e)`, and `Λ_{f₂}` lives on prime powers.
  - `|Λ_{f₂}(n)| ≤ log n · (S ⋆ |a|)(n)`, with `S(d²) = d⁹`. This gives absolute convergence on `Re w > 11/2` from
    the mean-square bound alone; no Ramanujan–Petersson bound is used.

**`levelTwoExplicitFormula`**: for every `u ∈ C²_c(ℝ, ℂ)`,
`Σ_ρ m_ρ û(ρ) = (1/2π)∫ û(1/2 + ir)K(r) dr − Σ_n Λ_{f₂}(n)n^{−5}(u(log n) + u(−log n))`.
The sum is over the zeros of `F2`, and there is no polar term. In `ExplicitFormulaFor` form:
`ExplicitFormulaFor F2 0 (cuspArchSide (9/2) 2) a2 a2`, with `a2(n) = Λ_{f₂}(n)n^{−9/2}`.

### 10.3 Stage 2: the twists `f₂ ⊗ ψ` and their root numbers (6225173)

Let `ψ` be a primitive quadratic character mod odd `r`. `twistF2 ψ` is TauCeti's `CuspForm.twist` of `f₂`, at
level `2r²`, with coefficients `ψ(n)a(n)` (`coeff_twistF2`).

- **The Atkin–Li step** (`f2_translate_fricke`). If `r ∣ 2uv + 1`, the matrix `((2uv + 1)/r, u; 2v, r)` lies in
  `Γ₀(2)`. This gives `f₂(u/r − 1/(2r²z)) = −32r¹⁰z¹⁰f₂(z + v/r)`. The factor `−32` is `w₂·2^{k/2}`, with S73's
  Fricke sign `w₂ = −1` and `k = 10`.
- **The averaged translate** `H_ψ(τ) = Σ_a ψ(a)f₂(τ + a/r)` (`birch`, `birch_fricke`).
  `u ↦ −(2u)⁻¹` is an involution of `(ℤ/r)ˣ` (`iota`), and `ψ(−(2u)⁻¹) = ψ(−2)ψ(u)` for quadratic `ψ`. So
  `H_ψ(W_{2r²}z) = −32r¹⁰z¹⁰ψ(−2)H_ψ(z)`.
- **The twist is the averaged translate**: `twistF2 ψ = r⁻¹g(ψ)ψ(−1)H_ψ` (`twistF2_apply`), by Mathlib's Fourier
  transform of a primitive character.
- **Fricke eigenvalue** `−ψ(−2)` (`normalizedFricke_twistF2`). TauCeti's link to the completed `L`-function then
  gives **`Λ(f₂ ⊗ ψ, 10 − s) = ψ(−2)Λ(f₂ ⊗ ψ, s)`** (`twistF2_functional_equation`). This is Atkin–Li's root number
  `w(f)ψ(−N)` at `N = 2`, `w(f) = +1`. When `ψ(−2) = −1` the central value vanishes (`L_twistF2_five_eq_zero`).
- **Kronecker characters.** `chiD` is TauCeti's `fundamentalDiscriminantCharCast` for a fundamental discriminant
  `D`. Then `χ_D(−2) = sign(D)χ₈(D)` (`chiD_neg_two`), and `twist_chiD_functional_equation` holds for odd `D`.
  - For `D = −t` with `t ≡ 3 (mod 4)` squarefree (`isFundamentalDiscr_neg`), `χ_D` agrees with S76's `rayChi t` on
    odd `m` (`chiD_natCast_eq_rayChi`).
  - Its root number is `−1` exactly when `t ≡ 7 (mod 8)` (`chiD_neg_two_of_neg`).
- **`class_seven_twist_and_ray`.** For `t ≡ 7 (mod 8)` squarefree, `L(f₂ ⊗ χ_{−t}, 5) = 0` by the sign, and
  `b(tm²) = 0` for every `m ≥ 1` by S76's `cubeSum_P4Z_class_seven`. One class of square classes is empty on both
  sides: on the lattice it is the three-squares theorem, and on the `L`-function side it is the sign. Waldspurger's
  theorem (1981) relates the two sides, and is not used.

### 10.4 Stage 3: the ray as a quotient of explicit formulas (77813e5)

- `LSeries_rayChi_eq`: S76's `rayChi t` is `χ_{−t}` with its Euler factor at `2` removed. So
  `L(s, rayChi_t) = (1 − χ_{−t}(2)2^{−s})L(s, χ_{−t})` on `Re s > 1`.
- **`LSeries_ray_eq_quotient`**: for `t ≡ 3 (mod 4)` squarefree and `Re s > 11`,
  `Σ_m b(tm²)m^{−s} = b(t)·L(f₂, s) / ((1 − χ_{−t}(2)2^{4−s})·L(s − 4, χ_{−t}))`. Here `L(f₂, s)` is TauCeti's `L`
  of `f2₁`, joined to S76's Euler product by `aLift_eq_heckeEuler` (`rfl`).
- **`rayQuotientExplicitFormula`** (any primitive `χ ≠ 1`) and **`rayExplicitFormula_chi`** (`χ = χ_{−t}`). The
  explicit formula of `L(f₂, s + 9/2)/L(s + 1/2, χ)`, the ray in the unitary variable, is the difference of two of
  §7's formulas:
  - *zeros minus poles*: `Σ_{F2(ρ) = 0} m_ρ û(ρ) − Σ_{ξ_χ(ρ) = 0} m_ρ û(ρ − 1/2)`. The zeros of `ξ_χ`, moved by
    `−1/2`, are the ray's poles;
  - *archimedean*: `cuspArchSide (9/2) 2 u − dirichletArchSide χ (u e^{−x/2})`;
  - *primes*: coefficients `Λ_{f₂}(m)m^{−9/2} − χΛ(m)m^{−1/2}` at `u(log m)` and
    `Λ_{f₂}(m)m^{−9/2} − conj(χΛ(m))m^{1/2}` at `u(−log m)`.

  The proof applies `dirichletExplicitFormula` to `u(x)e^{−x/2}`, the Tate twist of §7.4 by `j = −1/2`. That moves
  the zeros, the poles and the prime coefficients together (`bilatFourier_mul_exp`). Then it subtracts.
- **The two kinds of pole.**
  - The finite Euler factor at `2` vanishes on the line `Re s = 4`. For `t ≡ 3 (mod 8)`, `χ_{−t}(2) = −1` and the
    points are `4 + πi(2k + 1)/log 2`. These are the log-periodic poles S73 §11 found for the `r₃` rays from the
    lattice side (STRUCTURES 1.112, 1.114).
  - The zeros of `L(s − 4, χ_{−t})` lie in `4 < Re s < 5`, and on `Re s = 9/2` under GRH for `χ_{−t}`, taken as a
    hypothesis only.
  - For `t ≡ 7 (mod 8)`, `χ_{−t}(2) = +1` and the factor would put a pole at `s = 4`. The ray is identically zero
    there (§10.3), so nothing is lost.

### 10.5 Stage 4 (Waldspurger), not built

The calibration in l-functions-and-physics Note 10 / DERIVATIONS 10.4 is
`b(t)² = 54.33364353·t^{9/2}·L(f₂ ⊗ χ_{−t}, 5)` for squarefree `t ≤ 47`, `t ≢ 7 (mod 8)`. It is Waldspurger's
theorem (1981) for the cube's form of weight `11/2`. That form is now in Lean as a form on `Γ₀(4)` in Shimura's
sense (S76, `Braiding/HalfIntegralBridge`, `halfIntegralLaw_cubeForm`, 1889710; STRUCTURES 1.123). It is not in
Kohnen's plus space (`b(1) = 12`), so the plus-space form of the theorem (Kohnen–Zagier 1981) does not apply as
stated. The vanishing half of the proportionality is §10.3's `class_seven_twist_and_ray`. The rest is the theorem
itself, which the brief did not ask for.

### 10.6 Open

- The explicit formula for `L(f₂ ⊗ χ_D, s)` itself, in the shape of §10.2. The functional equation is §10.3's. The
  twisted Euler product is S76's times `χ_D`. Order one comes from the same FE pair. Positivity on the imaginary
  axis does not survive the twist. So `F(1) ≠ 0`, i.e. `L(f₂ ⊗ χ_D, 11/2) ≠ 0`, needs another argument: the Euler
  product at the edge, or a numerical certificate.
- The pole side of §10.4 for the Euler factor at `2`. It is an explicit, finite correction, `log 2` times a Dirac comb
  in `u`, and is not yet written as a term of `ExplicitFormulaFor`.
- Waldspurger (§10.5).

Classical: Hecke (1936–37) for the completion and Euler product of a newform; Atkin and Lehner (1970), Atkin and
Li (1978) for the Fricke eigenvalue of a twist; Weil (1967) for twists as averages of translates and their
functional equations; Weil (1952) for the explicit formula; Shimura (1973) for the lift and its rays; Waldspurger
(1981) for central values.
Our links reached Atkin–Li's root number `w(f)χ_D(−N)` and the class `t ≡ 7 (mod 8)` of the three-squares theorem
as one statement. No novelty is claimed.
