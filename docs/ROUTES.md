# Routes: classical results and how the corpus reached them

Each row names a classical result, the route by which this corpus reached it in Lean, and the route usually taken.
The evidence is a Lean name, the file that proves it and its entry in [`STRUCTURES.md`](STRUCTURES.md), where the
statement, the main names and the classical sources are set out. Every theorem named below depends only on `propext`,
`Classical.choice` and `Quot.sound`, and none uses `sorry` or `native_decide` (rechecked with `#print axioms`,
8 December 2026).

## Few objects, many results

Most rows come from four kinds of object, each one used again and again:

- **Quadratic lattices and their theta series.** The hexagonal lattice `ℤ[ρ]` and the square lattice `ℤ[i]`; the
  integers of `ℚ(ζ₁₂)` in Mathlib's fundamental cone; the four quaternary lattices of level 37 and the 22 quaternion
  ideal lattices of level 389; the theta function `θ` and the Jacobi forms of index one; Igusa's `χ₁₀`; the eta
  product `η(z)²η(11z)²`. Rows 1, 2, 3, 7, 9, 11, 12, 13, 14, and the lattice `ℤ³` of Fourier modes in row 10.
- **The two elliptic points `i` and `ρ` of the upper half-plane**, that is the curves `E_i : y² = x³ − x` and
  `E_ρ : y² = x³ + 1` with complex multiplication by `ℤ[i]` and `ℤ[ρ]`. Rows 1, 2, 7.
- **One-variable kernels against which sums are compared:** Riesz weights for the explicit formula, and Stirling's
  periodic kernel `P(t) = (fract t − fract t²)/2`. Rows 6, 8.
- **Lattices in a representation over a discrete valuation ring:** Ribet's walk and the Selmer classes it produces.
  Rows 4, 5.

## The routes

| # | Result (classical source) | Our route | Usual route | Evidence |
|---|---|---|---|---|
| 1 | The hexagonal lattice minimises every Gaussian theta sum (Montgomery 1988), hence the Epstein zeta function (Rankin 1953, Cassels 1959, Ennola and Diananda 1964); `Im(τ)⁶\|Δ(τ)\|` is largest at `ρ`; the stable Faltings height of an elliptic curve over `ℚ` is smallest at `j = 0` (Deligne 1984) | a lattice inequality at `ρ` in which the six units cancel the linear terms; Conway's topograph relation `Σb² = s²/2 + (2/√3)s` near `ρ + 1`; 85 boxes checked in exact rational arithmetic | Montgomery's two monotonicity lemmas from the Jacobi triple product; Deligne through the Kronecker limit formula | `montgomeryThetaMinimal`, `epsteinMinimalAtRho`, `im_pow_six_mul_norm_discriminant_max` in [`Szpiro/MontgomeryBoxes.lean`](../tau-track/TauTrack/Szpiro/MontgomeryBoxes.lean); `im_pow_six_mul_norm_discriminant_le_rho`, `stableFaltingsHeight_E27Q_minimal` in [`Szpiro/MontgomeryDeligne.lean`](../tau-track/TauTrack/Szpiro/MontgomeryDeligne.lean) (1.159, 1.165, 1.167); Comparator challenge `HexagonalMinimum` in morley-smith-formal ([pull request 5](https://github.com/rmorleysmith/morley-smith-formal/pull/5)) |
| 2 | Tate's conjecture in `L`-function form for `E_i × E_ρ` (a pole of order 2 at `s = 2`) and for `H⁴(E_i² × E_ρ²)` (order 11 over `ℚ`, 18 over `ℚ(ζ₁₂)`) (Hecke 1918–20, Deuring 1953, Tate 1965) | Hecke cancellation `Σ_{N𝔞 ≤ x} Ψ(𝔞) = O(x^{3/4})` by weighted lattice-point counts in Mathlib's fundamental cone, where the infinity type is a harmonic weight of mean zero | Hecke's analytic continuation and functional equation (theta series, Poisson summation), then non-vanishing on the edge (Hecke, Landau) | `hasPoleOfOrder_LH2Mixed_unconditional` in [`HodgeRho/PsiCrossHecke.lean`](../tau-track/TauTrack/HodgeRho/PsiCrossHecke.lean), `hasPoleOfOrder_LH4Fourfold` in [`HodgeRho/FourfoldTate.lean`](../tau-track/TauTrack/HodgeRho/FourfoldTate.lean) (1.163, 1.166, 1.169) |
| 3 | The newforms of levels 37 and 389 have analytic rank 1 and 2 | the newform built from the theta series of the 22 quaternion ideal classes (Brandt matrices, Eichler's relation); `L′(f, 1)` and `L″(f, 1)` as rapidly convergent series bounded in exact rational arithmetic, with no Ramanujan–Petersson bound for `f` | `f` obtained from the curve by modularity (Wiles; Breuil, Conrad, Diamond and Taylor); the derivatives by numerical evaluation with error bounds (Buhler, Gross and Zagier 1985) or through the Gross–Zagier formula | `newform389` in [`BSDLadder/Newform389.lean`](../tau-track/TauTrack/BSDLadder/Newform389.lean), `analyticRank_newform389` in [`BSDLadder/Newform389Rank.lean`](../tau-track/TauTrack/BSDLadder/Newform389Rank.lean) (1.149, 1.161) |
| 4 | Ribet's lemma: a residually reducible representation has a lattice with non-split reduction (Ribet 1976) | one defect quadratic per group element, with the bound from linearity in the matrix | stable lattices by compactness of the image and completeness of the coefficient ring (the Bruhat–Tits tree) | `ribet_lemma` in [`S73/RibetWalk.lean`](../tau-track/TauTrack/S73/RibetWalk.lean) (1.44) |
| 5 | Ribet's Selmer classes for `(13, 4)`, `(61, 4)` and `(691, 12)`, and Herbrand's step (Ribet 1976, Herbrand 1932) | Selmer groups computed from units, Herbrand through Stickelberger, one place relaxed | Poitou–Tate duality, or Iwasawa theory (Mazur and Wiles) | `NewformRep.ribet_class_ramified_five_four_nine` and its siblings in [`GaloisSelmer/ZetaLoop.lean`](../tau-track/TauTrack/GaloisSelmer/ZetaLoop.lean) (1.75) |
| 6 | Weil's explicit formula for `ζ` and `ζ_K`, with the archimedean term (Weil 1952, Barner 1981) | the zeros as eigenfunctions of a Sturm–Liouville operator, from a Riesz formula; the archimedean term by integration by parts on the half-line | contour integration of `ζ′/ζ` with the digamma function | `zetaExplicitFormula` in [`S75/ArchCompare.lean`](../tau-track/TauTrack/S75/ArchCompare.lean), `zeta_rieszWeil`, `dedekind_rieszWeil` in [`S75/RieszWeil.lean`](../tau-track/TauTrack/S75/RieszWeil.lean) (1.79, 1.81) |
| 7 | `L(0, χ_K) = 2h/w`, and the Chowla–Selberg formula in Gamma form for the nine imaginary quadratic fields of class number one | the value `−1` of the Epstein zeta function at `s = 0`, with no Gauss sum, root number or per-field `L(0)` | Dirichlet's class number formula with the functional equation (Gauss sums); the Kronecker limit formula with Lerch's formula | `LFunction_χK_zero`, `chowlaSelberg_gamma` in [`S73/ChowlaSelbergGamma.lean`](../tau-track/TauTrack/S73/ChowlaSelbergGamma.lean) (1.88) |
| 8 | Lerch's formula `∂ₛζ(0, a) = log Γ(a) − ½ log 2π` (Lerch 1894) | Stirling's remainder: `ζ(s, a)` and `log Γ(a)` share the one periodic kernel `P`; no Bohr–Mollerup, convexity or Stieltjes constants | Hurwitz's or Hermite's integral formula with Binet's second formula, or the functional equation of Hurwitz's zeta function | `deriv_hurwitzZeta_zero` in [`Zeros/LerchStirling.lean`](../tau-track/TauTrack/Zeros/LerchStirling.lean) (1.143); Comparator challenge `LerchFormula` in morley-smith-formal ([pull request 5](https://github.com/rmorleysmith/morley-smith-formal/pull/5)) |
| 9 | The transformation law of half-integral weight for Kohnen's plus space (Shimura 1973, Kohnen 1980) | `h·θ = φ(4τ, 0) + q·φ(4τ, 2τ)`: a Jacobi form at two points and the square law | Poisson summation for `θ`, generators of `Γ₀(4)` and a branch of `√(cz + d)` | `plusP_modular` in [`Siegel/PlusSpace.lean`](../tau-track/TauTrack/Siegel/PlusSpace.lean) (1.42) |
| 10 | Leray–Hopf weak solutions of the Navier–Stokes equations on `T³` (Leray 1934, Hopf 1951) | Fourier–Galerkin approximation, with compactness by Tychonoff on `ℤ³ × ℚ` and a uniform Lipschitz bound for each mode | Aubin–Lions compactness in Sobolev spaces | `exists_lerayHopf` in [`S73/LerayHopf.lean`](../tau-track/TauTrack/S73/LerayHopf.lean) (1.153) |
| 11 | Jacobi's derivative formula, squared: `ϑ′(0)² = 4π²η⁶` (Jacobi 1829) | from genus two: `∂_z²χ₁₀ = −8π²Δ(τ)Δ(τ′)` on the product locus, and `dim S₁₂ = 1` | the Jacobi triple product | `orderTwo_chiTen` in [`S73/DiagonalOrderTwo.lean`](../tau-track/TauTrack/S73/DiagonalOrderTwo.lean), `orderTwo_chiTen_diag` in [`S73/DiagonalOrderTwoFull.lean`](../tau-track/TauTrack/S73/DiagonalOrderTwoFull.lean) (1.40, 1.41) |
| 12 | The parametrization `X₀(11) → 11a1` has Manin constant 1: the period lattice of `y² + y = x³ − x² − 10x − 20` is `2πi` times the period lattice of `f = η(z)²η(11z)²`, so `Area(ℂ/Λ) = 4π²⟨f, f⟩` with modular degree 1 (Fricke 1922; Manin 1972; Zagier 1985; Edixhoven 1991) | Fricke's functions built from `E₄`, `E₂(z) − 11E₂(11z)` and `η(z)²η(11z)²` satisfy the equation (Sturm bounds); the Eichler integral is their elliptic logarithm; the difference of the two Weierstrass functions along it is a modular function of weight 0 for `Γ₀(11)`, bounded at both cusps, hence 0, so the two lattices have the same `g₂`, `g₃` | `X₀(11)` has genus one and is 11a1 (Fricke, Klein); the Manin constant from Néron models (Mazur, Edixhoven) or from periods computed numerically (Cremona's tables) | `modularParametrization11`, `covolume_periodLattice_E11C_eq`, `cusp_zero_order_five` in [`Szpiro/X0ElevenParametrization.lean`](../tau-track/TauTrack/Szpiro/X0ElevenParametrization.lean); `faltingsHeight_E11Q_eq` in [`Szpiro/FaltingsHeight.lean`](../tau-track/TauTrack/Szpiro/FaltingsHeight.lean); `maninLattice_E11Q`, `minimalRealPeriod_E11Q_eq_five_mul_Lf_one` in [`Szpiro/ManinLattice11.lean`](../tau-track/TauTrack/Szpiro/ManinLattice11.lean) (1.173, 1.177) |
| 13 | Eichler–Shimura for 11a1: `a_p(E) = a(p)` for every prime `p ≠ 11`, where `f = η(z)²η(11z)² = Σ a(n)qⁿ`; hence `L(E, s) = L(f, s)`, the rank clause of the Birch and Swinnerton-Dyer conjecture for 11a1, and the full conjecture for 11a1 given `#Ш = 1` (Eichler 1954, Shimura 1958; Birch and Swinnerton-Dyer 1965) | the Cartier operator at `q⁰`: the coefficient of `q^{p−1}` in the pulled-back differential of row 12's parametrization is `a_p(E)` mod `p` (Hasse's invariant); Hecke's recursion with `a(n) = O(n)` gives `\|a(p)\| ≤ p + 1`; Hasse's bound and the Eisenstein congruence mod 5 then force equality; point counts at `p = 2, 3, 5` | the congruence relation `T_p = F + V` on the Jacobian of `X₀(11)` in characteristic `p` (Eichler, Shimura, Igusa), or modularity of all semistable curves (Wiles, Taylor–Wiles) | `frobeniusTrace_curve11a2_eq_newform11`, `modularity_E11Q`, `analyticOrderAt_eq_finrank_E11Q`, `exists_isContinuationOn_univ_E11Q`, `birchSwinnertonDyer_E11Q_of_card_sha` in [`Szpiro/EichlerShimura11.lean`](../tau-track/TauTrack/Szpiro/EichlerShimura11.lean); `frobeniusTrace_eq_coeff_pred` in [`Szpiro/CartierHasse.lean`](../tau-track/TauTrack/Szpiro/CartierHasse.lean) (1.177) |
| 14 | Eichler–Shimura for 37a1: `a_p(E) = a_p(f)` for every prime `p ≠ 37`, where `E : y² + y = x³ − x` and `f` is the newform of level 37; hence `L(E, s) = L(f, s)` and the rank clause of the Birch and Swinnerton-Dyer conjecture for 37a1: every continuation of `L(E, s)` vanishes to order exactly `1 = rank E(ℚ)` at `s = 1` (Eichler 1954, Shimura 1958; Birch and Swinnerton-Dyer 1965) | Mazur and Swinnerton-Dyer's parametrization `X₀(37)⁺ → E` written in theta series of four quaternary lattices (a weight-16 identity by Sturm's bound); its pulled-back formal logarithm has Hecke coefficients, and Hecke's recursion at `p` is Hazewinkel's functional equation, so Frobenius on the formal group satisfies the same quadratic; no Hasse or Hecke bound | the congruence relation `T_p = F + V` on the Jacobian of `X₀(37)` in characteristic `p` (Eichler, Shimura, Igusa), or modularity of all semistable curves (Wiles, Taylor–Wiles) | `FormalES.frobeniusTrace_eq_of_subst_log` in [`BSDLadder/FormalEichlerShimura.lean`](../tau-track/TauTrack/BSDLadder/FormalEichlerShimura.lean); `traces37`, `modularity_E37Q`, `analyticOrderAt_eq_finrank_E37Q`, `exists_isContinuationOn_univ_E37Q` in [`BSDLadder/EichlerShimura37.lean`](../tau-track/TauTrack/BSDLadder/EichlerShimura37.lean) (1.149, 1.184) |

## Checking a row

From `tau-track/`, build the module and print the axioms of its theorems, for example for row 8:

```
lake build TauTrack.Zeros.LerchStirling
```

and in a scratch file

```
import TauTrack.Zeros.LerchStirling
#print axioms TauTrack.Zeros.LerchStirling.deriv_hurwitzZeta_zero
```

Large import closures may need `LEAN_MAIN_USE_THREAD=1 LEAN_STACK_SIZE_KB=2097152`. Results that are finished are
restated in short `Challenge.lean` files importing only Mathlib and checked by Lean's
[Comparator](https://github.com/leanprover/comparator) in
[morley-smith-formal](https://github.com/rmorleysmith/morley-smith-formal). Rows 1 and 8 are stated there as
`tau-track/TauTrack/HexagonalMinimum/Challenge.lean` (theta sums, the Epstein zeta function and `Δ`) and
`tau-track/TauTrack/LerchFormula/Challenge.lean`; from `tau-track/` run
`lake comparator --config=TauTrack/HexagonalMinimum/comparator.json` (likewise for `LerchFormula`).
