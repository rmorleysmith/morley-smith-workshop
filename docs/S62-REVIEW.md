# S62 review: one `L`-function seen twice, and the doubling picture

29 Nov 2026, night, after S5b. This reviews what S62 proved, how it fits with the rest of the roadmap,
and what it gives for continuation and higher genus. Results proved in Lean have their file and
theorem name, and use standard axioms only. Classical results are credited. "From memory" marks
statements not yet checked against a source.

## 1. The picture in one paragraph

S62 began as a side quest on the `L`-function of `H²(E_i × E_i)` and ended on the spectral side of the
genus-two Siegel Eisenstein series. The two halves are about **one** `L`-function, `Sym²`.

- **Geometric half.** `H²(E × E) = H²(E)² ⊕ H¹ ⊗ H¹`, and `H¹ ⊗ H¹ = Sym²H¹ ⊕ Λ²H¹`. So the central
  object factors as `L(H², s) = ζ(s − 1)³ · L(Sym² E_i, s)`. For the CM curve,
  `L(Sym² E_i, s) = L(χ₋₄, s − 1) L(η(4z)⁶, s)`. This is classical: `Sym²` of an induced
  representation is the induction of `ψ²` plus `χ_K` times the norm. The factorisation in this form is
  proved in `H2Package.lean`; the word `Sym²` is not used there.
- **Automorphic half.** The genus-two Eisenstein series, restricted near the diagonal `ℍ × ℍ ⊂ ℍ₂`, has
  Taylor coefficients in the coupling `τ` that expand over level-one eigenforms `F ⊗ F`. Their
  coefficients are `L(Sym² F, ·)` (`HeckeSpectral.lean`, tonight).

So the CM curve gives `Sym²` through its cohomology, and the Siegel series gives `Sym²` through
pullback. Both are instances of one classical mechanism, **doubling**:

- the group of genus `g` sits twice inside genus `2g`;
- the Lagrangians of genus `2g` are sorted by how they meet the splitting;
- the generic stratum consists of graphs of Hecke correspondences;
- pairing against `F ⊗ F` gives the standard `L`-function of `F`, the `L`-function of the
  orthogonal dual group `SO(2g + 1)`.

At `g = 1`, the standard `L`-function is `Sym²`, the adjoint of `PGL₂ ≅ SO(3)`. This was Garrett
(1984) and Böcherer (1985) for Siegel Eisenstein series, and Piatetski-Shapiro and Rallis (1987) in
general (the "doubling method").

## 2. What is proved (S62, all in `tau-track/TauTrack/S62/`)

| Layer | Statement | Files |
|---|---|---|
| Central object | `L(H², s) = ζ(s−1)³L(χ₋₄, s−1)L(η(4z)⁶, s)`: local factors at every odd `p`, Bell-series gluing, the analytic identity on `Re s > 4`, then the true half-plane `Re s > 2` | `H2Package`, `HeckeBridge`, `GaloisTate` (half-plane) |
| Tate shape | `L(η(4z)⁶, σ) > 0` for `σ > 0`, so the pole at `s = 2` has order exactly 3 (4 over `ℚ(i)`); Frobenius on `NS` is `diag(χ₋₄(p), 1, 1, 1)`, whose invariants have rank 3, equal to the pole order | `TatePole`, `GaloisTate` |
| Ideals of `ℤ[i]` | `L(H²/ℚ(i), s)` as a sum over ideals, `Σ_{N𝔞=n}ψ(𝔞) = c(n)`, the factor at 2 explained | `IdealSum` |
| Genus one | the algebraic part is `ζ(s−1)²·¼E*(i, s−1)`, the coprime Eisenstein series at the CM point | `H2Package`, `LagrangianGenusOne` |
| Higher genus | the Siegel Eisenstein series of genus `m` as an Epstein sum over Plücker points of Lagrangians: invariant, convergent for `s > C(2m, m)/2`; genus two on the null cone of a `(3, 2)` form; `#LG(N, 2N)(𝔽_p) = ∏(pᵏ + 1)` by Schubert cells | `LagrangianEpstein`, `LagrangianPoints` |
| Split / non-split | the split Lagrangians are exactly `x = 0`, and give `E_1(z)E_1(w) = 2·split(diag(z, w))`; the non-split ones with a given `x` form one `SL(2, ℤ)²`-orbit, the primitive Hecke matrices of determinant `x²`; the coupling `τ` sees only non-split terms | `LagrangianSplit`, `LagrangianNonSplit`, `LagrangianHecke`, `LagrangianHeckeSum` |
| Kernels | the corrected `τ²` coefficient is `Σ_x (k+1)(2k−1)x² K_{k+2,x²}`; each `K_{κ,x²}(·, w)` is a level-one cusp form | `LagrangianNonSplitSum`, `LagrangianSpectral`, `LagrangianCusp` |
| Unfolding | `K = Σ_{Γ∞\Γ} (cz+d)^{−κ}H(γz, w)` through Hermite seeds; Lipschitz expansion of the seed; `∫_𝒟 K f̄ y^κ = 2∫_strip H f̄ y^κ`; strip Parseval; reproducing property at `n = 1` | `LagrangianUnfold`, `LagrangianSeed`, `LagrangianStrip`, `StripParseval`, `LagrangianPetersson` |
| **Hecke (tonight)** | `∫_𝒟 K_{κ,x²}(·, w) f̄ y^κ = C_κ Σ_{ge=\|x\|} μ(g)g^{−κ}(e²)^{1−κ}(T_{e²}f^ρ)(w)` with TauCeti's `Tₙ`, by the content fibration of Hermite matrices and Möbius inversion | `PeterssonHecke`: `petersson_heckeKernel_hecke`, `_eigen` |
| **Spectral (tonight)** | **`K_{κ,x²}(z, w) = C_κ Σ_F primAF F \|x\| · F(z)F(w)/⟨F, F⟩`** over the level-one newform basis, every `κ > 6` | `HeckeSpectral`: `heckeKernel_spectral` |
| **Pullback shape (tonight)** | **`ζ(k)ζ(2k − 2)·(∂²_τ/2 − (1/k)∂_z∂_w)Pl_k\|_{τ=0} = Σ_F 2(k+1)(2k−1)C_{k+2}·L(Sym² F, 2k)/⟨F, F⟩·F(z)F(w)`**, every `k > 6` | `HeckeSpectral`: `heat_spectral` |
| **Weight 12 (tonight)** | `C₁₂ = π/(2⁹·11)`; `K_{12,x²} = c_xΔ⊗Δ` with `c_x·(225/2048)Λ(Δ, 2)Λ(Δ, 3)` explicit; the weight-10 constant `ζ(10)ζ(18)A = 19π/(2⁸⟨Δ, Δ⟩)·L(Sym² Δ, 20)` | `HeckeKernelTwelve` |

The script `scripts/numerics/hecke_kernel_spectral.py` checked items 1–3 to `10⁻⁸`. They are now
theorems. Item 4 is the `τ⁰` part, below.

The library gave most of what was needed:

- Mathlib supplied Lipschitz, the `q`-expansions, Möbius inversion and `ζ`.
- TauCeti supplied `Tₙ` and its coefficients, the newform basis, the Petersson pairing and the
  rational slash.
- The corpus already had a lot (what TauCeti and Mathlib do not have):
  - Shimura's `Σ a(n²)n^{−s}` (S6);
  - `⟨Δ, Δ⟩` through `Λ(Δ, 2)Λ(Δ, 3)` (S34, `SturmZagier`);
  - the reality and orthogonality of newforms (`TwoForms`);
  - `T_nΔ = τ(n)Δ` (`RamanujanTau`);
  - the strip integrals (`RankinSelberg/`).

## 3. General statements: how the pieces fit

**(G1) The orbit-sum principle.** Every `L`-function in S62 is an orbit sum over Lagrangians,
restricted to a sub-domain and paired with something.

- *Genus one.* `E*(i, s)` sums over the Lagrangians of `ℤ²` (primitive vectors). At the CM point `i`
  it is `4ζ(s)L(χ₋₄, s)`, the Dedekind zeta of `ℚ(i)`.
- *Genus two.* The Plücker–Epstein sum over the null vectors of `x² + yz + uw` is the degree-two
  Siegel Eisenstein series.
- *Genus `m`.* The same sum over Plücker points in `Λ^mℤ^{2m}`.

The Euler factors come from counting the same objects over `𝔽_p` (`LagrangianPoints`, S58's Dickson
count).

**(G2) The splitting principle (proved in genus two).** On `ℍ × ℍ ⊂ ℍ₂`, a Lagrangian of `ℤ⁴` either
splits, at `x = 0`, as a pair of genus-one Lagrangians, or is the graph of a Hecke correspondence of
degree `x²`.

The general statement is Garrett's double-coset decomposition `P\Sp(2a + 2b)/(Sp(2a) × Sp(2b))`, by
the rank `r` of the coupling block, `0 ≤ r ≤ min(a, b)` (Garrett 1984, from memory). Our `x` is the
invariant of the stratum `r = 1` when `a = b = 1`. The strata are:

- `r = 0`: the products of lower Eisenstein series (the Tate/Eisenstein part);
- `r = min(a, b)`: the Hecke correspondences (the cuspidal part);
- intermediate `r`: the Klingen-type mixtures.

**(G3) The content principle.** "Primitive versus all" is Möbius inversion over the content, in three
guises:

- in matrices: the content fibration of `PeterssonHecke`;
- in arithmetic functions: `primAF = (μ·n^{−κ}) ∗ (a(n²)n^{2−2κ})`, S57's Dirichlet algebra and Bell map;
- in `L`-functions: dividing by `ζ(s + κ)`.

The same step turns `E` into `E*`, and the full Zagier kernel `ω_n` into our primitive `K_n`. Each
time it costs one zeta factor, and the factors collect into the normaliser of (G4).

**(G4) The normaliser principle.** The factor `ζ(k)ζ(2k − 2)` in `heat_spectral` is the standard
normaliser of the degree-two Siegel Eisenstein series of weight `k`. In genus `g` it is
`ζ(k)∏_{i=1}^{g}ζ(2k − 2i)` (from memory; Langlands' constant term). The same zeta values at the
residue point give the volume:

- the Siegel volume `V_n = 2∏π^{−k}Γ(k)ζ(2k)` (S58, `Volume.lean`, `Tamagawa.lean`);
- the Tamagawa number of `Sp` (S58);
- on the orthogonal side, the mass formula (S63).

So one family of zeta products is the denominator of the pullback, the volume of the fundamental
domain, and the mass of the genus.

**(G5) The orthogonal principle (the owner's key fact, genus two is orthogonal).** `Sp(4) ≅ Spin(3, 2)`.
The Plücker points are null vectors of a `(3, 2)` form. The split hyperplane `x = 0` is a `(2, 2)`
subspace, `SO(2, 2) ~ SL₂ × SL₂`, and the coordinate `x` normal to it is the Hecke degree.

The `L`-function that appears is the one of the orthogonal dual: the 3-dimensional representation of
`SO(3) = PGL₂^∨`, which is `Sym²`. This is why `Sym²` and no other `L`-function appears: the doubling
embedding `SL₂ × SL₂ ⊂ Sp₄` is `SO(2, 2) ⊂ SO(3, 2)`, the stabiliser of a vector of length `x²`.

**(G6) The two halves are one object (classical, not yet a Lean statement).** `L(H²(E_i × E_i), s)` is
`ζ(s − 1)³L(Sym² f_E, s)`, with `f_E = η(4z)²η(8z)²` of level 32. The pullback of the genus-two
Eisenstein series of level `Γ₀(32)` to `ℍ × ℍ`, paired with `f_E ⊗ f_E`, would give `L(Sym² f_E, ·)`.
That is the transcendental part of the central object, `L(χ₋₄, s − 1)L(η(4z)⁶, s)`.

So the central object, the Tate classes (split part, (G2)) and the spectral side are three views of
one restriction problem. Lean has the level-one case tonight and the level-32 factorisation from
earlier in the day. The level-32 pullback would join them.

## 4. Continuation

What each object needs, and the route closest to what we have:

| Object | Route | In hand |
|---|---|---|
| `E*(z, s)` (genus one) | theta inversion / Poisson | **done in the corpus**: `Zeros/EisensteinFE.lean`, `EisensteinValues.lean` (continuation and `Λ(z, 1−s) = Λ(z, s)`, so the functional equation of `ζ(s)L(s, χ₋₄)`) |
| `L(f × f, s)`, hence `L(Sym² f, s)` | Rankin–Selberg against `E*(z, s)` | **done in the corpus**: `RankinSelberg/TwoForms.lean` (`rsΛ₂`, the functional equation `rsΛ₂_one_sub`, the residue). Since `Σ\|a_n\|²n^{−s} = ζ(s−k+1)L(Sym² f, s)/ζ(2s−2k+2)` (S6's identity in another form), **the meromorphic continuation of `L(Sym² F, s)` to `ℂ` is a short step from S6 plus `rsΛ₂`** |
| `L(H²/ℚ, s)`, `L(H²/ℚ(i), s)` | Hecke `L`-functions of `ψ²` and `χ₋₄`, or the line above at level 32 | `χ₋₄`: Mathlib. `η(4z)⁶`: weight-3 CM form; continuation via its Mellin transform is the standard route, and the corpus has the Mellin machinery for level-one and level-11 forms (`ElevenFunctionalEquation/`) |
| Siegel Eisenstein `E_m(Z, s)` | Langlands (constant terms), or Poisson on the null cone through Siegel–Weil, or the Fourier–Jacobi expansion in genus two | the Plücker form (`LagrangianEpstein`); the Jacobi side (`Siegel/Jacobi*.lean`, `FourierJacobi.lean`); the volume (S58) |
| The pullback identity in `s` | replace `det(CZ + D)^{−k}` by `det^{−k}\|det\|^{−2s}`. S2–S5b go through with the archimedean integral changed. The identity then continues in `s` on both sides at once; this is Garrett's and Böcherer's proof of the continuation of the standard `L`-function | everything except the non-holomorphic kernel |

**The general statement.**

1. Every `L`-function we have touched is a coefficient of one Eisenstein series on a larger symplectic
   group, restricted to a product.
2. Its continuation is the continuation of that Eisenstein series.
3. In genus one, that continuation is theta inversion, which the corpus has.

The cheapest next continuation in Lean is the second row: `L(Sym² F, s)` meromorphic on `ℂ`, from
`rsΛ₂` and S6.

## 5. Higher genus: the doubling ladder

For a Siegel eigenform `F` of genus `g`:

1. Embed `ℍ_g × ℍ_g ⊂ ℍ_{2g}`.
2. Restrict the genus-`2g` Eisenstein series (an orbit sum over Lagrangians in `ℤ^{4g}`, Plücker
   points in `Λ^{2g}ℤ^{4g}`).
3. Sort the Lagrangians by coupling rank `r` (G2).
4. Pair the top stratum with `F ⊗ F`.

The top stratum consists of graphs of Hecke correspondences of `Sp(2g)`. They are indexed by the
similitude classes `GSp(2g, ℤ)`-double cosets. Their sum over a fixed similitude is the genus-`g` Hecke
kernel, the analogue of our `K_{κ,x²}`. The pairing gives `L(std F, s)`, of degree `2g + 1`
(Böcherer 1985; Piatetski-Shapiro–Rallis 1987; from memory).

| Step | Genus one into two (S62, done) | Genus two into four (next rung) | In the corpus |
|---|---|---|---|
| Lagrangians, Plücker | `ℤ⁴`, `Λ²`, `(3, 2)` null cone | `ℤ⁸`, `Λ⁴ℤ⁸` (70 coordinates) | `LagrangianEpstein` (all genus), `Siegel/Lagrangian*.lean` |
| Split/non-split | `x = 0` vs `x ≠ 0` | ranks `r = 0, 1, 2` of a `2 × 2` coupling block | — |
| Hecke matrices | primitive `M`, `det M = x²` | `GSp(4, ℤ)` double cosets of similitude `x²` | `Siegel/Hecke*.lean`, `HeckeLagrangian.lean` (`m = p` gap: lifting `Sp(4, 𝔽_p)`) |
| Unfolding | `Γ∞\SL₂`, Hermite seeds, strip | Siegel parabolic, Siegel's domain | S58: `FundamentalDomain`, `InvariantMeasure`, `Volume` |
| Cusp forms, Petersson, Hecke | TauCeti (level one) | `Siegel/CuspForm.lean`, `Siegel/Petersson.lean`, `SiegelPhi*` | partial |
| `L`-function | `Sym²` (degree 3) | standard of degree 5, and the spinor of degree 4 (S59(b)) | Andrianov (S18) for spinor |

Two features stay the same up the ladder:

- the orthogonal reading of (G5), with `Sp(2g)` the stabiliser in `SO(2g + 1, 2g)` of a vector,
  which is where the standard `L`-function of degree `2g + 1` comes from;
- the content principle (G3), with the elementary divisors of the coupling block replacing `x`.

The Witt-vector bookkeeping of S59 is the Euler-factor side of the same ladder: the spinor factor as a
Witt product, the standard factor as `[1] + Σ([βᵢ] + [βᵢ⁻¹])`.

## 6. Gains for the rest of the roadmap

- **S64 (Rankin–Cohen meets the strip).**
  - (b), the kernel normalisation at weight 12, is done by another route (`heckeKernel_twelve_explicit`).
  - (c), the `τ²` coefficient for every `k`, is done in spectral form (`heat_spectral`).
  - What remains of S64 is (a), Rankin's formula for `⟨Δ, Δ⟩`, and (d). Combined with tonight's
    work, (a) would give `c_x` through `L(Δ, 10)L(Δ, 7)/ζ(6)` as well, a second evaluation of the
    same constant.
- **S57 (Dirichlet programme).** The content fibration is the matrix form of the Möbius step. `primAF`
  is now the spectral coefficient of a geometric kernel.
- **S58 (Siegel domain) and S63 (mass formula).** The open domain `𝒟ᵒ`, the invariant measure and
  `fd =ᵃᵉ fdo` were used throughout. (G4) ties the zeta normaliser to `V_n` and to the mass.
- **S61 (Hilbert spaces).** The Petersson space with an orthogonal eigenbasis is now in use. `K_{κ,x²}`
  is `T_{x²}`, primitive part, of the reproducing kernel, written in the eigenbasis.
- **S59 (genus two through Witt vectors).** The next rung of §5 is S59(b)'s degree-4 and degree-5
  factors seen automorphically.
- **Central object.** (G6) places `L(H²/ℚ(i))` as the level-32 instance of tonight's identity.
- **Weil positivity notes.** These asked to come back "with Hecke eigenforms". In `heat_spectral`
  the coefficient of `F ⊗ F` is `2(k + 1)(2k − 1)C_{k+2}L(Sym² F, 2k)/⟨F, F⟩`. Here `⟨F, F⟩ > 0`, and
  `L(Sym² F, 2k) > 0`, because each Euler factor is `|1 − α²p^{−2k}|²(1 − p^{−k−1})` by Deligne's
  bound. So each coefficient is a nonzero real number of sign `(−1)^{(k+2)/2}`, the sign of `C_{k+2}`.
  Positivity in Lean would need the Euler product of `Sym²` and that bound.

## 7. Proposed next steps (not agreed)

1. **Garrett's pullback at `τ = 0`, level one, every `k > 6`:**
   `E⁽²⁾_k(diag(z, w)) = ½E_k(z)E_k(w) + C_k Σ_F L(Sym² F, 2k − 2)/(ζ(k)ζ(2k − 2)⟨F, F⟩)·F(z)F(w)`.
   - All the parts exist: the split part (`LagrangianSplit`) and the expansion (`heckeKernel_spectral`).
   - Only the `τ⁰` analogue of `hasSum_heat_kernel` is missing.
   - This is the script's item 4. Small to medium.
2. **`L(Sym² F, s)` meromorphic on `ℂ`**, from `rsΛ₂` (corpus) and S6. Small to medium.
3. **The level-32 pullback** joining the central object, (G6). Large: level-`N` unfolding and newforms
   of level 32.
4. **The `s`-variable pullback**, the continuation of `Sym²` by doubling. Large.
5. **The genus-four rung of §5, stated.** Lagrangians of `ℤ⁸` by coupling rank, in Lean. Medium.
