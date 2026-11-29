# S62: the H² package of `E_i × E_i`: three zetas, their local factors, and the orbit sum

Side quest from the Siegel work (owner, 29 Nov 2026, night). The aim is one object that links
the Hasse–Weil L-function of the surface `E_i × E_i` (`E_i : y² = x³ − x`) to the lattice `ℤ[i]`
and to the genus-one orbit sum, and that later stages can extend to higher genus.

  `L(H²(E_i × E_i), s) = ζ(s − 1)³ · L(χ₋₄, s − 1) · L(η(4z)⁶, s)`   (away from `2`)

## What the corpus already had (survey, 29 Nov 2026)

| Piece | Where | Form |
|---|---|---|
| Trace of Frobenius on `H²` at each odd `p`: `2p + a_p² = 3p + χ₋₄(p)p + c_p(η(4z)⁶)` | `S54/Hodge16.lean` `trace_H2_eq_eta` | first coefficient of the Euler factor only |
| Split/inert readings: four classes of weight `p` at `p ≡ 1 (4)`; `3p − p` at `p ≡ 3 (4)` | `S54/Gauss32.lean` `trace_H2_split`, `trace_H2_inert` | traces |
| `det(1 − X(g ⊗ g)) = (1 − (a² − 2d)X + d²X²)(1 − dX)²` | `S41/TensorEuler.lean` | polynomial identity |
| `η(4z)⁶ = Σ_{α primary} α² q^{N(α)}` at **every** `n` | `S56/Ladder32.lean` `rung4_two` | lattice sum |
| Multiplicativity, Bell series `1/(1 − c_p X + χ₋₄(p)p²X²)`, Euler product of `L(η(4z)⁶, s)` | `S56/RungMultiplicative`, `RungBell`, `RungEulerProduct` | Euler product |
| `η(4z)⁶` as a cusp form, Mathlib's `L`-function | `S56/RungForms.lean` | modular form |
| `ψ(α) = λ(α)α²` as a Hecke character; `psiCoeff` | `S41/GaussianHecke.lean` | equal to the eta coefficients by script only (`n ≤ 8000`) |
| `Z_{ℤ[i]}(s) = 4ζ(s)L(s, χ₋₄) = 4ζ_{ℚ(i)}(s)`, continuation, residue `π` | `S41/GaussianFlux.lean` | Epstein |
| Kronecker's limit formula for `E*(z, s) = Σ y^s/|cz + d|^{2s}` | `S54/KroneckerLimit.lean` | orbit sum, genus one |
| Pole orders of products of Dirichlet `L`-functions | `S41/PoleCount.lean` | `HasPoleOfOrder` |

Nothing linked these. The stages below do.

## Stages

- **(a) The local zeta of `H²` at every odd `p`.** Künneth: `H² = Λ²H¹ ⊕ (H¹ ⊗ H¹) ⊕ Λ²H¹`, so
  `det(1 − X Frob | H²) = (1 − pX)² · det(1 − X(g ⊗ g))`. It factors as
  `(1 − pX)³ (1 − χ₋₄(p)pX)(1 − c_p X + χ₋₄(p)p²X²)`, with `c_p` the coefficient of `η(4z)⁶`.
- **(b) The global coefficients.** `h2Fun = id³ * (χ₋₄ · id) * c` (Dirichlet convolution). Its Bell
  series at every odd `p` is the inverse of the local factor in (a), and at `2` it is `(1 − 2X)^{−3}`.
  This is the Hasse–Weil gluing, as formal Euler products.
- **(c) Analytic factorisation.** `L(h2Fun, s) = ζ(s − 1)³ L(χ₋₄, s − 1) L(η(4z)⁶, s)` on a
  half-plane of absolute convergence.
- **(d) The orbit sum at the CM point.** `E*(i, s) = Z_{ℤ[i]}(s) = 4ζ(s)L(χ₋₄, s)`. So the
  algebraic part is `ζ(s − 1)² · ¼E*(i, s − 1)`: the genus-one orbit sum evaluated at `i`.
- **(e) Poles.** `ζ(s − 1)³ L(χ₋₄, s − 1)` has a pole of order exactly `3` at `s = 2`, the number
  of curves defined over `ℚ`. Open: `L(η(4z)⁶, 2) ≠ 0`, which would give the full `L(H², s)` the
  same order. That is the edge of absolute convergence; for Hecke characters it is Hecke's
  theorem, not in the libraries.
- **(f) Bridge.** `psiCoeff n` (S41) is the lattice coefficient `c(n)` (S56), which turns S41's
  script check into a theorem.
- **(g) Toward higher genus (statement level).** The Siegel Eisenstein series is the Epstein zeta
  of the Plücker form over primitive Lagrangian bottom rows (HeightMax's identity). Dickson's
  counts are the local factors of that orbit sum. A later stage.

Lean files go in `tau-track/TauTrack/S62/`.

## Progress (29 Nov 2026, night)

- **(a)–(e) done** (`S62/H2Package.lean`): `h2CharPoly_curve32`, `bell_h2Fun`,
  `bell_h2Fun_mul_h2CharPoly`, `bell_h2Fun_two`, `LSeries_h2Fun` (`Re s > 4`),
  `LSeries_h2Fun_eq_orbit`, `hasPoleOfOrder_h2_algebraic` (order 3),
  `hasPoleOfOrder_h2_algebraic_gauss` (order 4 over `ℚ(i)`).
- **(f) done** (`S62/HeckeBridge.lean`): `psiCoeff_eq_rungFun`, `psiCoeff_eq_coeff_eta16`.
- Correction to the survey: the lattice-sum form of `η(4z)⁶` was already proved at every `n` in S56
  (`rung4_two`), not only at primes.
- **(e′) The Tate shape, done** (`S62/TatePole.lean`, owner's request, 29 Nov 2026, night):
  `L(η(4z)⁶, σ) > 0` for every real `σ > 0`, because `η(4it)⁶ > 0` and Mathlib's `Λ` is the
  Mellin integral on the imaginary axis (`L_ofReal_pos_of_imagAxis`, a lemma for any cusp form
  positive there). Hence `hasPoleOfOrder_LH2`: the full `L(H², s)` has a pole of order exactly `3`
  at `s = 2`. Also `L(η(4z)⁶, 3/2) ≠ 0` (the centre), the lattice series equal to Mathlib's `L`,
  and `tate_shape_gauss` (order `4` over `ℚ(i)` beside the Hodge rank `4`). No Hecke nonvanishing
  needed.
- **(e″) The Galois side and base change, done** (`S62/GaloisTate.lean`, 29 Nov 2026, night). A
  survey first: S51 already had conjugation on the classes with fixed rank `3`
  (`finrank_fixedHodge`), and S43 had the four curves as a `ℤ`-basis of `NS`. New:
  `frobMap_cmMap` (`Frob ∘ [c] = [c^p] ∘ Frob` on `y² = x³ − x`, `c^p = χ₋₄(p)c`);
  `toMatrix_frobNS` (Frobenius on `NS` is `diag(χ₋₄(p), 1, 1, 1)`);
  `h2CharPoly_curve32_galois` (the algebraic Euler factor is `det(1 − pX·Frob_p | NS)`);
  `galoisInv_oddPrimes` (invariants = S51's `fixedHodge`, rank 3); `tate_EiEi_rat` (pole order =
  invariant rank); `pmul_chiA_rungFun_two` (`η(4z)⁶ ⊗ χ₋₄ = η(4z)⁶`); `LH2_mul_LH2tw` and
  `tate_EiEi_gauss` (base change: order 4 = rank of `NS`, ramified factor `1 − 2^{1−s}` explicit).
- **The true half-plane, done** (`H2Package.lean`): `|c(n)| ≤ n·d(n)` (`abs_rungFun_two_le`) gives
  `rungCoeff_two_summable` on `Re s > 2`; `LSeries_h2Fun` and the orbit form now hold there; the
  identity theorem extends S56's `L`-identification to `Re s > 2` (`TatePole.lean`).
- **(e‴) Ideal sums, done** (`S62/IdealSum.lean`, owner's request, 29 Nov 2026, night). Every
  factor of `L(H²/ℚ(i), s)` as a sum over Mathlib's ideals of `𝓞 K = ℤ[i]`:
  `idealCoeff_psiIdeal` (`Σ_{N𝔞=n} ψ(𝔞) = c(n)`, via `(𝔞, u) ↦ u·gen 𝔞` onto the elements of norm
  `n`, four units); `psiIdeal_eq_zero_of_even` (conductor at `(1 + i)`); `idealLSeries_absNorm`
  (`ζ_{ℚ(i)}(s − 1)`); `idealLSeries_psi`; `LH2Gauss_eq`; `LH2Gauss_mul_eq`
  (`(1 − 2^{1−s}) L(H²/ℚ(i), s) = L(H², s) L(H² ⊗ χ₋₄, s)`: the factor at `2` explained);
  `tate_EiEi_ideals` (order `4` = rank `NS`); `idealLSeries_absNorm_eq_realEisenstein` (the Tate
  classes over `ℚ(i)` are `(¼E*(i, s − 1))⁴`: ideal counts from the Eisenstein series).
- Étale, surveyed 29 Nov 2026 and not pursued: `H²_ét(E_i × E_i)` and the cycle class map cannot
  be stated on Mathlib or TauCeti today (details in `IdealSum.lean`'s Status). Later option: the
  Tate module `T_ℓ E_i` through TauCeti's `tateModuleGaloisRepresentation`.
- **(g) Higher genus, done** (owner's request, 29 Nov 2026, night; three files).
  `S62/LagrangianEpstein.lean`: `siegelEpstein m s Z = Σ_p q_Z(p)^{−s}` over the Plücker points of the
  primitive Lagrangian bottom rows, with terms `det Im(γZ)^s` (`siegelEpstein_term`); `plucker_mul`
  (`p(γδ) = p(γ)δ^{(m)}`, Cauchy–Binet); `siegelEpstein_smul` (`Sp(2m, ℤ)`-invariance);
  `summable_siegelEpstein` (`s > C(2m, m)/2`); genus two, `q32_pt5` (the Plücker point is isotropic for
  `x² + yz + uw`, signature `(3, 2)`). `S62/LagrangianPoints.lean`: `natCard_lagrangianSub`
  (`#LG(N, 2N)(𝔽_p) = ∏_{k=1}^{N}(p^k + 1)`, from Dickson's frames) and `natCard_lagrangianSub_eq_sum`
  (`Σ_{S ⊆ [N]} p^{ΣS}`, the Schubert cells). `S62/LagrangianGenusOne.lean`: `siegelEpstein_one`
  (`E_1 = coprimeEisenstein`), `siegelEpstein_one_I` (`ζ(2s)E_1(i, s) = 4ζ_{ℚ(i)}(s)`) and
  `idealLSeries_absNorm_eq_siegelEpstein` (the central object's Tate-class factor is
  `¼ζ(2s − 2)E_1(i, s − 1)`). Also: `Siegel/FundamentalDomain.lean`'s `smul_gU_val` renamed `smul_gU_val'`
  (it clashed with `Siegel/Fourier.lean`'s, so the Siegel and S62 towers could not be imported together).
- **(g′) The split part and the pairing, done** (owner, 29 Nov 2026, night: "genus two is orthogonal" as a
  key fact; `S62/LagrangianSplit.lean`). `height_splitSp` (`det Im(γ·diag(z, w)) = Im(γ₁z)Im(γ₂w)`);
  `pt5_splitSp` (split Plücker points = Segre tensors on the hyperplane `x = 0`, signature `(2, 2)`);
  `splitPl_eq_iff`, `splitEquiv` (coprime pairs ≃ split points × sign); `coprimeEisenstein_mul_eq_splitPart`
  (`E_1(z)E_1(w) = 2·split`), `coprimeEisenstein_mul_le_siegelEpstein` (`≤ 2E₂(diag(z, w))`, `s > 3`);
  `splitPart_I`, `idealLSeries_absNorm_sq_eq_splitPart` (the central object's Tate factor is the square of
  the split part at `diag(i, i)`); `j_eq_sum_plucker` (`det(CZ + D) = ⟨p(γ), π(Z)⟩` in every genus) and
  `height_smul_eq_pairing` (the orbit sum and the Kähler potential in orthogonal form).
- **(g″) The non-split part and the coupling, begun** (owner, 29 Nov 2026, night: begin as suggested, to get
  a feel; the off-diagonal as a "rotational coupling"; keep geodesics and the Grassmannian in view;
  `S62/LagrangianNonSplit.lean`). `j_coupled` (`det(CZ + D) = a(zw − τ²) + bz + cw + d − 2xτ`: the coupling
  pairs only with `x`); `plA_mul_plD_sub` (`ad − bc = −x²`, so a non-split Lagrangian is the graph of a Hecke
  correspondence `g` of determinant `x²`); `height_nonsplit` (`det Im(γ·diag(z, w)) = 1/(4x² cosh²(ρ(w,
  −\overline{g·z})/2))`, a function of a hyperbolic distance); `deriv_tau_lagrangian`,
  `heat_correction_lagrangian` (for `F = det(CZ + D)^{−k}`: `∂_τF = 2kx·det^{−k−1}` and
  `½∂_τ²F − (1/k)∂_z∂_wF = (k + 1)(2k − 1)x²·det^{−k−2}` at `τ = 0`: split terms drop out, non-split ones are
  weighted by the degree `x²`). Next: the sum over Lagrangians (interchange, `k > 3`), grouping by Hecke
  double coset, the spectral side.
- **(g‴) The sum and the double cosets, done** (owner, 29 Nov 2026, night: "continue with the sum and then the
  double coset"; borrow spectral ideas without Mathlib, check the corpus). `S62/LagrangianNonSplitSum.lean`:
  `hasSum_heat` (for `k > 6`, `½∂_τ²E_k − (1/k)∂_z∂_wE_k = (k + 1)(2k − 1) Σ_p x² ⟨p, π⟩^{−k−2}` at `τ = 0`; uniform
  polydisc bounds, termwise derivatives by Cauchy's estimate). `S62/LagrangianHecke.lean`: Lagrangian Plücker
  points are primitive (`exists_bezout`), Hecke matrices are primitive (`heckeM_prim`), equivariance
  (`plX_mul_splitSp`), `(x, M)` determines the point, `nonsplit_orbit` (one `SL(2, ℤ)²`-orbit for each `x ≠ 0`),
  `heckeM_surj` (Hecke matrices = primitive matrices of determinant `x²`, via TauCeti's Shimura 3.32–3.33 at
  level 1). Spectral inputs found (corpus scan, 29 Nov 2026): TauCeti `Petersson/` (inner product, Hecke adjoint,
  orthonormal eigenbasis), `LevelOne/Hecke.lean`, `LevelOne/Eigenbasis.lean`, `MaassForms/`, `Laplacian.lean`;
  corpus `RankinSelberg/` (unfolding, `SymSquare.lean`), `Haberland/`, `Zeros/EisensteinLaplace.lean`. Absent:
  Selberg transform, point-pair invariants, reproducing/Bergman kernels, Poincaré series. Proposed route
  (holomorphic, no spectral theorem needed since `S_k` is finite-dimensional): the reproducing kernel of
  `S_{k+2}`, the Petersson pairing of the `x`-kernel with an eigenform as its Hecke eigenvalue, then
  `Σ_x λ(x²)x^{−s}` against `L(Sym² f)` from `RankinSelberg/SymSquare.lean`.
- **(g⁗) Both classification items done, spectral side begun** (owner, 29 Nov 2026, night: finish the two
  items, then the spectral side). `S62/LagrangianHeckeSum.lean`: `mem_splitSet_iff` (**the split points are
  exactly `{x = 0}`**: `det M = 0` and `M` primitive give `M = u vᵀ`, and `u`, `v` are the bottom rows of
  `γ₁`, `γ₂`); `fiberEquiv` (**the fibre over `x ≠ 0` is in bijection with the primitive matrices of determinant
  `x²`**); `hasSum_heat_kernel` (**the corrected `τ²` coefficient is `Σ_x (k + 1)(2k − 1) x² K_{k+2, x²}(z, w)`**, with
  `K_{κ,n} = Σ_{M prim, det n} (M₀₁zw + M₀₀z + M₁₁w + M₁₀)^{−κ}`). `S62/LagrangianSpectral.lean`:
  `heckeKernel_smul_left`, `heckeKernel_smul_right` (**`K_{κ,n}` is modular of weight `κ` in each variable**, by
  reindexing `M ↦ gᵀM` and `M ↦ M·PgP`); `summable_heckeKernel` (absolute convergence, `κ > 6`, `n = x²`).
  `K_{κ,n}` is the primitive part of Zagier's kernel `ω_n` (Zagier 1977, §5). Unfolding against the
  reproducing kernel of `S_κ` gives `ω_n = C_κ n^{1−κ} Σ_f a_f(n) f(z)f(w)/(f, f)`,
  `C_κ = (−1)^{κ/2}π/(2^{κ−3}(κ − 1))`; then `K_{κ,n} = Σ_{d² ∣ n} μ(d)d^{−κ}ω_{n/d²}` and
  `Σ_y a_f(y²)y^{−s} = L(Sym² f, s)/ζ(2s − 2κ + 2)` give, for `x^{2j}`-weighted sums,
  `Σ_{x ≥ 1} x^{2j}K_{κ,x²} = C_κ/(ζ(κ − 2j) ζ(2κ − 4j − 2)) · Σ_f L(Sym² f, 2κ − 2 − 2j) f(z)f(w)/(f, f)`.
  - `j = 0`, `κ = k`: the `τ⁰` non-split part of the weight-`k` series is
    `2C_k/(ζ(k)ζ(2k − 2)) Σ_f L(Sym² f, 2k − 2) f ⊗ f/(f, f)`, the cusp part of Garrett's pullback formula
    (Garrett 1984; Böcherer 1985), here read off from the Plücker decomposition.
  - `j = 1`, `κ = k + 2`: **the corrected `τ²` coefficient is
    `2(k + 1)(2k − 1) C_{k+2}/(ζ(k)ζ(2k − 2)) · Σ_f L(Sym² f, 2k) f(z)f(w)/(f, f)`**, `f` over the normalised
    eigenforms of weight `k + 2`: the next critical value down. Each heat-corrected Taylor coefficient in `τ`
    sees one critical value `L(Sym² f, 2κ − 2 − 2j)`, the set in Zagier's 1977 theorem; compare the
    differential operators on pullbacks of Böcherer–Satoh–Yamazaki (1992).
  - Numerics (`scripts/numerics/hecke_kernel_spectral.py`, asserting): at `κ = 12`, `K_{12,n}/(Δ(z)Δ(w))` is the
    same at three pairs of points and equals the predicted constant for `n = 1, 2, 3, 4, 6, 9` to `≤ 3·10⁻¹⁰`
    (with `(Δ, Δ) = 1.0353620568·10⁻⁶`); the `j = 1` sum matches `L(Sym² Δ, 20) = 0.998568068…` to `2·10⁻⁸`, the
    `j = 0` sum matches `L(Sym² Δ, 22)` to `2·10⁻¹¹`.
  - Lean route for the rest: (S1) holomorphy of `K(·, w)` (as for `holPl`); (S2) cuspidality, `K → 0` as
    `Im z → ∞`, uniform in `Re z`; (S3) the reproducing integral
    `∫_ℍ f(z)((w − z̄)/2i)^{−κ}y^κ dμ = (4π/(κ − 1)) f(w)`, by the `q`-expansion and the Lipschitz integral
    `∫_ℝ e^{2πinz}(z̄ − w)^{−κ}dx`; (S4) unfolding over `SL(2, ℤ)\M_n` into `T_n`, with TauCeti's
    `peterssonInnerCosets` and the Hecke adjoint; (S5) expansion in the basis
    `exists_peterssonOrthonormalBasis_eigenformAwayFromLevel` (level 1: `LevelOne/Eigenbasis.lean`); (S6) the
    Möbius step and the `Sym²` Dirichlet series, against `RankinSelberg/SymSquare.lean`. None of S3–S4 is in
    Mathlib, TauCeti or the corpus (octo; grep of "reproducing", "Bergman", "Poincar", 29 Nov 2026).
- **S1–S2 done** (owner, 29 Nov 2026, night: "Yes, S1–S2"). `S62/LagrangianCusp.lean`: holomorphy in each
  variable (`differentiableOn_heckeKernel_left/right`); `K(z, w) → 0` as `Im z → ∞`
  (`tendsto_heckeKernel_atImInfty`: `|L_M| ≥ |M₀₁w + M₀₀| Im z`, and `|L_M(i, w)| ≤ 2|L_M(z, w)|` on the strip,
  then Tannery); **`heckeCuspForm : CuspForm 𝒮ℒ κ`**; symmetry `K(z, w) = K(w, z)`; **`K_{12,x²} = C_x Δ ⊗ Δ`**
  (`heckeKernel_twelve`, from `S₁₂ = ℂΔ`); **`heat_weight_ten`: the corrected `τ²` coefficient of the weight-10
  series is `A·Δ(z)Δ(w)`**, the constant `A` (by the script, `∝ L(Sym² Δ, 20)/(Δ, Δ)`) still needing S3–S6.
  Corpus tools for the rest (owner's pointer, 29 Nov 2026): `CauchyDirichlet/EigenSeries.lean` and `Bell.lean`
  for S6 (the Bell series of an eigenform is `1/(1 − a_pX + p^{k−1}X²)`, so `Σ_e a(p^{2e})X^e` is its even
  part, a local identity for `eq_of_bell_eq`); `CauchyDirichlet/Hecke.lean` (`T_n = Σ_{ad=n} a^{k−1}V_aU_d`)
  for the `T_n` that S4 produces; `CauchyDirichlet/IsogenyCycles.lean` and S48's `T_n` on `E_i × E_i`: the
  fibre over `x` is the primitive part of the isogeny cycle of degree `x²`, the non-split Lagrangians being
  graphs of cyclic isogenies.
- **S6 done, S3 begun** (owner, 29 Nov 2026, night: "S6 and then move on to the rest, from S3"). S6
  (`S62/LagrangianSymSq.lean`, on the corpus's `symSq` and Bell series): `sqAF_eq` (`a(n²)` = `L(Sym² f)` ∗
  `ζ(2s − 2k + 2)^{−1}` in the Dirichlet algebra), `LSeries_sqAF_mul_riemannZeta` (Shimura's
  `Σ a(n²)n^{−s} ζ(2s − 2k + 2) = L(Sym² f, s)`), `LSeries_primAF` (the primitive `x`-coefficient's series
  `= L(Sym² f, s + 2k − 2)/(ζ(s + k)ζ(2s + 2k − 2))`). Route for S3–S5 revised to Zagier's unfolding over the
  cusp, so the reproducing integral over all of `ℍ` is not needed: (S3a) Hermite seed and unfolding,
  **done** (`S62/LagrangianUnfold.lean`: `unfoldEquiv : Pairs × seedSet n ≃ primMats n`, `heckeKernel_unfold`:
  `K(z, w) = Σ_{(c,d)} (cz + d)^{−κ} H(γz, w)`); (S3b) Lipschitz expansion of `H` in `z`, **done**
  (`S62/LagrangianSeed.lean`: `seedEquiv : seedSet n ≃ seedIndex n × ℤ`, seeds `[[a, 0], [b₀ + at, n/a]]`;
  `seedKernel_expansion`: `H = (−2πi)^κ/(κ − 1)! Σ_{(a,b₀)} a^{−κ} Σ_m m^{κ−1} e(m(z + (dw + b₀)/a))`, from Mathlib's
  `EisensteinSeries.qExpansion_identity`); (S4) complex unfolding, **done up to one integrability input**
  (`S62/LagrangianStrip.lean`: general unfolding `∫_strip G = ∫_𝒟ᵒ Σ_{Γ∞\PSL} G(γz)` for periodic `G`, nonnegative
  and complex; `integral_fdo_heckeKernel`: `∫_𝒟ᵒ K(z, w) f̄ y^κ dμ = 2 ∫_strip H f̄ y^κ dμ` given
  `∫_strip |H f̄ y^κ| < ∞`); (S4′) that integrability and (S5) the strip integral, **done**
  (`S62/StripParseval.lean`: for `Φ = (Σ A_m q^m)·conj(Σ B_n q^n)·y^κ`, `∫_strip |Φ| < ∞` and
  `∫_strip Φ = Σ_m A_m conj(B_m) Γ(κ − 1)/(4πm)^{κ−1}`, Hecke's bound for `B = a(f)`;
  `S62/LagrangianPetersson.lean`: `petersson_heckeKernel`, `∫_𝒟ᵒ K_{κ,x²}(z, w) f̄ y^κ dμ =
  2 Σ_m c_m(w) conj(a_m) Γ(κ − 1)/(4πm)^{κ−1}` with `c_m` the seed's coefficients, for every level-one cusp
  form; `petersson_heckeKernel_one`, the reproducing property at `n = 1` with the constant
  `C_κ = (−1)^{κ/2}π/(2^{κ−3}(κ − 1))` of the numerics). (S5b) **done** (owner, 29 Nov 2026, night: "Good idea"). Route: not the Ramanujan sums but the slash
  form. `S62/PeterssonHecke.lean`: the series is `C_κ Σ_{(a,b₀)} a^{−κ} f^ρ((dw + b₀)/a)` over the seeds
  (`petersson_heckeKernel_slash`); TauCeti's `T_n` evaluated on any function (`heckeSlashLevelOne_apply`);
  the content fibration (Hermite matrices of determinant `x²` and content `g` = `g` × primitive ones of
  determinant `(x/g)²`) and Möbius inversion (`primHermiteIdx_moebius`) give
  `∫_𝒟 K f̄ y^κ = C_κ Σ_{ge=|x|} μ(g)g^{−κ}(e²)^{1−κ}(T_{e²}f^ρ)(w)` (`petersson_heckeKernel_hecke`), and
  for an eigenform with real coefficients `C_κ(Σ μ(g)g^{−κ}(e²)^{1−κ}ε(e²))f(w)` (`petersson_heckeKernel_eigen`).
  The bracket is S6's `primAF F |x|` (`primAF_eq`). `S62/HeckeSpectral.lean`: with the corpus's reality
  and orthogonality of the newform basis (`RankinSelberg/TwoForms.lean`), **`heckeKernel_spectral`**:
  `K_{κ,x²}(z, w) = C_κ Σ_F primAF F |x| F(z)F(w)/⟨F, F⟩`; **`heat_spectral`**: for every `k > 6`,
  `ζ(k)ζ(2k − 2)·(τ² coefficient) = Σ_F 2(k + 1)(2k − 1)C_{k+2}L(Sym² F, 2k)/⟨F, F⟩·F(z)F(w)`.
  `S62/HeckeKernelTwelve.lean`: `C₁₂ = π/(2⁹·11)`; `heckeKernel_twelve_explicit` (the constant of S1–S2,
  through the corpus's `⟨Δ, Δ⟩ = (225/2048)Λ(Δ, 2)Λ(Δ, 3)`); `heat_weight_ten_symSq` (the constant `A` of
  `heat_weight_ten`: `ζ(10)ζ(18)·A = 19π/(2⁸⟨Δ, Δ⟩)·L(Sym² Δ, 20)`). Items 1–3 of
  `scripts/numerics/hecke_kernel_spectral.py` are now theorems; item 4 (the `τ⁰` part, `L(Sym² Δ, 22)`)
  needs the `τ⁰` analogue of `hasSum_heat_kernel`.
- Open: the cycle class map (étale, above); `ψ` as Mathlib's idelic `HeckeCharacter`; for (g): the sharp
  abscissa `(m + 1)/2`, Plücker points ↔ `P(ℤ)\Sp(2m, ℤ)` up to sign, the
  spectral side of the `τ⁰` non-split part and of the Eisenstein (split) part, `periodPl = S41.plucker`,
  continuation and poles (Langlands), the bridge from the `LG` counts to the local densities of
  `Siegel/Tamagawa.lean`.
