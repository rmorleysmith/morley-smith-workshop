# S75: zeta, positivity and Tate, consolidated

ROADMAP row S75. Input: `docs/GEMINI-ZETA-TATE-NOTE-2026-12-06.md` (the note), a suggestion list from a partial read
of the repository by another AI model. This account records what the files say about each claim of the note, then the
work done on tasks T1–T4 and the plan for T5.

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
