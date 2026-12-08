# Construction sheet: the analytic kernel of Gross–Zagier (S79, stage G1)

8 Dec 2026, lane D. This sheet comes before the Lean. It refines the G1 paragraph of
`tau-track/TauTrack/GrossZagier/Sheet.lean` and §4 G1 of `docs/S79-HEEGNER-PLAN.md`.

- **Sources.** Gross–Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), Ch. IV
  `[memory]`. Also used:
  - Sturm, *Projections of C^∞ automorphic forms*, Bull. AMS 2 (1980) `[memory]`, for holomorphic projection;
  - Zagier, *Modular forms whose Fourier coefficients involve zeta-functions of quadratic fields* (1977)
    `[memory]`, for the Rankin–Selberg method with an Eisenstein series of weight 1;
  - Gross, *Heegner points on X₀(11)* (CMS Conf. Proc. 17, 1995) `[memory]`, for a worked prime level.
- **What `[memory]` covers.** The shape of the coefficient formula in §1 (which sums occur, the arguments
  `m|D| ∓ nN`, the Legendre function at `1 + 2nN/(m|D|)`) is from memory of Gross–Zagier IV and is consistent with
  the derivation in §3. The constants (the main term, the genus factor `δ(n)`, powers of `u`) are not trusted. Step
  G1.0 calibrates them numerically before any Lean.
- **Libraries.** TauCeti at pin `0ebf08e`, Mathlib as pinned by tau-track, msf `origin/main`. Listing in §4,
  dated 8 Dec 2026.

## 1. The theorem

*Setting.*
- `N = 37`, `f ∈ S₂(Γ₀(37))` (G3 needs both `f_a` = 37a1 and `f_b` = 37b1).
- `K = ℚ(√−7)`, `D = −7`, `ε = χ_{−7}`, `h(K) = 1`, `u = |O_K^×|/2 = 1`.
- Heegner hypothesis: `ε(37) = (37/7) = (2/7) = 1`, so 37 splits. `β = 17`: `17² ≡ −7 (mod 148)`. The Heegner form is
  `[37, 17, 2]`, with root `τ_Q = (−17 + √−7)/74`, whose image is `P = (0, 0)` on 37a1 (H1 at 37, STRUCTURES
  1.211).
- `r(n) = #{ideals of norm n} = Σ_{d∣n} ε(d)`, `σ(n) = Σ_{d∣n} ε(d)`, `σ′(n) = Σ_{d∣n} ε(d) log(n/d²)`. At
  `h = 1`, `r = σ`. They are kept apart because they come from different objects: `r` from `θ_K`, `σ`, `σ′` from
  the Eisenstein series.

*Objects.*
- `θ_K(z) = ½ Σ_{λ∈O_K} e(N(λ)z) = ½ + Σ_{n≥1} r(n)qⁿ ∈ M₁(Γ₀(7), ε)`.
- `E*(z, s) = ½ Σ ε(d)(cz + d)^{−1}|cz + d|^{−2s} y^s`, summed over `(c, d) ≠ 0` with `7N ∣ c` and `(d, N) = 1`.
  It is weight 1 on `Γ₀(7N)` with character `ε`, absolutely convergent for `Re s > ½`, and equal to
  `L^{(N)}(2s + 1, ε)` times the sum over `Γ∞\Γ₀(7N)`.
- `Φ(z) = θ_K(z)·∂_s E*(z, s)|_{s=0}`, of weight 2 on `Γ₀(7N)`, and `Tr Φ = Σ_{γ∈Γ₀(7N)\Γ₀(N)} Φ|₂γ` on
  `Γ₀(N)` (8 cosets).
- `L_K(f, s) = L^{(N)}(2s − 1, ε)·Σ a(n)r(n)n^{−s} = L(f, s)·L(f ⊗ ε, s)`.

**Theorem G1** (Gross–Zagier IV `[memory]`, in our normalisation).
- **(a) Rankin–Selberg.** For every `f ∈ S₂(Γ₀(N))`, `L′_K(f, 1) = 4π·(f, Tr Φ)_{Γ₀(N)}`.
- **(b) Holomorphic projection.** There is `Φ_hol ∈ M₂(Γ₀(N))` with `(f, Φ_hol) = (f, Tr Φ)` for every cusp form
  `f`, and for `m ≥ 1`, `(m, N) = 1`:

  `a_m(Φ_hol) = C·[ r(m)(α log m + β) + Σ_{0<n<m|D|/N} δ(n) σ′(n) r(m|D| − nN)`
  `             − lim_{s→1} ( Σ_{n≥1} δ(n) σ(n) r(m|D| + nN) Q_{s−1}(1 + 2nN/(m|D|)) − κ/(s − 1) ) ]`.

  Here `Q_ν` is the Legendre function of the second kind, `δ(n) = 2` if `7 ∣ n` and `1` otherwise (the genus
  factor), and `C, α, β, κ` are explicit constants (logs of `4π`, `N`, `|D|`, Euler's `γ`,
  `L′(1, ε)/L(1, ε)`). All of these come from §3 and are calibrated in G1.0.

*What G3 needs.*
- Sturm's bound on `Γ₀(37)` in weight 2 is `2·38/12 < 7`, so `a₁, …, a₆` (and the Eisenstein part) decide a form
  in `M₂(Γ₀(37))`.
- For `m ≤ 5`, `m|D| = 7m < 37`, so the finite sum in (b) is empty.
- For `m = 6`, the only term is `n = 1`, with `r(42 − 37) = r(5) = 1 + ε(5) = 0`. For `m = 7`, it is `r(12) = 0`.
- So, if the shape is right, every coefficient G3 needs at `(37, −7)` is a main term plus one regularised Legendre
  sum. The height side has no finite-place intersections in this range either: GZ's finite local heights count the
  same `r(m|D| − nN)`.

## 2. Objects and how they interact

**The theta series.**
- `θ_K` is the theta series of the even binary lattice `(O_K, 2N)`, of level 7 and nebentypus `ε`. This is TauCeti's
  Hecke–Schoeneberg law (§4).
- At the cusp 0 of `Γ₀(7)`, Poisson summation over `O_K` gives the dual lattice `𝔡^{−1} = (1/√−7)O_K`. Since
  `𝔡 = (√−7)` is principal, `θ_K|W₇` is a multiple of `θ_K` (Fricke).
- The trace needs `θ_K|γ` for the 8 coset representatives of `Γ₀(7N)\Γ₀(N) ≅ P¹(𝔽₇)`: `T^j` composed with a fixed
  `γ₀ ∈ Γ₀(N)` with `7 ∤ c(γ₀)`, plus the identity. These are expansions in `q^{1/7}`.

**The Eisenstein series.**
- Fourier expansion at `∞`, by Lipschitz/Poisson in `d` for each `c`:
  `E*(z, s) = y^s L^{(N)}(2s+1, ε) + (Γ-ratio)·y^{−s}·(L-ratio) + Σ_{n≠0} σ_s(n) W_s(n, y) e(nx)`.
  - `σ_s(n) = Σ_{ab=n} ε(a) a^{−2s}`-type twisted divisor sums.
  - `W_s` is a confluent hypergeometric (Whittaker) function of weight 1.
- At `s = 0` the series is holomorphic. It is the weight-1 Eisenstein series of `ε`, `½L(0, ε) + Σ σ(n)qⁿ` up to
  normalisation: TauCeti's `charE1MF` with `(ψ, φ) = (1, ε)`.
- `∂_s` at `s = 0` gives:
  - for `n > 0`: `(σ′(n) + σ(n)·ℓ(y))·qⁿ`, with `ℓ(y)` from `∂_s y^s` and the Gamma factors;
  - for `n = 0`: `log y` and `L′/L(1, ε)`;
  - for `n < 0`: `σ(|n|)·Γ(0, 4π|n|y)·e^{2π|n|y}·e(nx)`, the only non-holomorphic piece, with `Γ(0, ·)` the upper
    incomplete gamma function.
- The other cusps of `Γ₀(7N)`: the Atkin–Lehner/Fricke action exchanges the series at `∞` and `0`. The trace in §1
  pairs `θ_K` in `q^{1/7}` with `E*` at the matching cusp, so the exponents add to `m` exactly when
  `k + nN = m|D|`. This is where `r(m|D| ∓ nN)` comes from.

**Holomorphic projection** (Sturm `[memory]`).
- For `Ψ` of weight 2 on `Γ₀(N)` with `Ψ(z) = Σ a_m(y) e(mx)` and suitable growth at the cusps:
  `a_m(Ψ_hol) = lim_{s→0} 4πm ∫₀^∞ a_m(y) e^{−2πmy} y^s dy`.
- Proof: pair with the weight-2 Poincaré series `P_m(z, s) = Σ_{Γ∞\Γ₀(N)} e(mγz)·j(γ, z)^{−2}·Im(γz)^s` and unfold.
  This series converges for `Re s > 0` only, so in weight 2 the limit `s → 0` is part of the statement. GZ handle
  the non-decaying constant terms at the cusps by subtracting an Eisenstein series first `[memory]`.

**Where the Legendre function enters.**
- The `n < 0` terms of `∂_s E*` multiply `r(k)qᵏ`, with `k − n = m`.
- The projection integral at `s = 0` is elementary:
  `4πm ∫₀^∞ Γ(0, 4πny) e^{−4πmy} dy = log(1 + m/n)`.
- With the level scaling of the trace (`m ↦ m|D|`, `n ↦ nN`), this becomes `log((m|D| + nN)/(nN))`, which is
  `2Q₀(1 + 2nN/(m|D|))`, since `Q₀(t) = ½ log((t + 1)/(t − 1))`.
- The sum over `n` of these terms diverges like `Σ 1/n`. The `y^s` regularisation turns `Q₀` into `Q_s` and the sum
  converges for `Re s > 0`. Hence the `lim_{s→1}` with `Q_{s−1}` and a pole subtracted.

## 3. The proof, step by step

- **G1.1.** `θ_K ∈ M₁(Γ₀(7), ε)` from TauCeti's general-level theta law, and its expansion at the cusps of `Γ₀(7)`
  (Poisson on `O_K`, the dual `𝔡^{−1}`).
- **G1.2.** `E*(z, s)`:
  - absolute convergence for `Re s > ½`;
  - the `Γ₀(7N)` law with `ε`;
  - `E* = L^{(N)}(2s+1, ε)·Σ_{Γ∞\Γ₀(7N)}`.
- **G1.3.** The Fourier expansion of `E*` at `∞` and at the cusps the trace meets:
  - continuation to a neighbourhood of `s = 0` through the expansion;
  - the value at 0 matches `charE1MF`;
  - `∂_s E*|₀` explicitly, as in §2.
- **G1.4.** Rankin–Selberg at level `7N`, for `Re s` large: `(f, θ_K E*(·, s̄)) = Γ(s+1)(4π)^{−s−1} L_K(f, s+1)`,
  by unfolding against the `Γ∞\Γ₀(7N)` sum.
  - The Euler identity `L^{(N)}(2s−1, ε)Σ a(n)r(n)n^{−s} = L(f, s)L(f ⊗ ε, s)` holds prime by prime: `p ∣ N`,
    `p = 7`, `p` split, `p` inert.
  - Continuation to `s = 0` by G1.3.
  - At `s = 0`, `L_K(f, 1) = 0` (sign `−1` under the Heegner hypothesis), so `L′_K(f, 1) = 4π(f, Φ)_{Γ₀(7N)}`.
- **G1.5.** The trace: `(f, Φ)_{Γ₀(7N)} = (f, Tr Φ)_{Γ₀(N)}`. This is TauCeti's adjoint of the trace, extended from
  cusp forms to `Φ` of moderate growth paired with a cusp form.
- **G1.6.** Holomorphic projection in weight 2:
  - the Poincaré series `P_m(z, s)`, `Re s > 0`;
  - unfolding;
  - the limit `s → 0` for `Ψ` = (Eisenstein correction) + `O(y^{−η})` at every cusp.
- **G1.7.** The coefficient integrals:
  - `∫₀^∞ y^s e^{−4πmy}(log y) dy` and the like (Gamma derivatives);
  - `∫₀^∞ Γ(0, ay) e^{−by} y^s dy` in closed form through `Q_s`, using Heine's integral (TauCeti's
    `Complex.legendreQ`);
  - at `s = 0`, the elementary `log(1 + b/a)`.
- **G1.8.** Assembly at `(37, −7)`: `a_m(Φ_hol)` for `1 ≤ m ≤ 6` as in §1. By the remark in §1 these need no finite
  sums.

**G1.0 (first, exploration only).** `scripts/numerics/gz_kernel_37.py`:
1. Compute the candidate `a_m` for `N = 37`, `D = −7`, `m ≤ 12`.
   - Evaluate `Q_{s−1}` by its hypergeometric form (TauCeti's `legendreQ_eq_regularizedGaussHGFun`; mpmath).
   - Take the limit `s → 1` after subtracting the pole. The pole comes from the asymptotics of
     `Σ σ(n)r(m|D| + nN) n^{−s}`.
2. Fit `C, α, β` and check that the result lies in `M₂(Γ₀(37)) = ⟨E, f_a, f_b⟩`. Twelve coefficients against three
   unknown constants plus three coordinates gives an overdetermined test.
3. Check the `f_a`-coordinate against `L′(E/K, 1) = L′(37a1, 1)·L(37a1 ⊗ ε, 1)`.
   - For `f_b`: `w(f_b ⊗ ε) = ε(−37) = −1`, so `L′(f_b/K, 1) = L(f_b, 1)L′(f_b ⊗ ε, 1)`.
   - Both coordinates are tested.
4. If the fit fails, the shape in §1 is wrong somewhere. Re-derive from §2 before any Lean.

## 4. Inputs: what exists (listed 8 Dec 2026)

Octo (scope `everything`) was queried for: holomorphic projection; Legendre function of the second kind; weight-one
Eisenstein series with character; Rankin–Selberg unfolding; derivative of Eisenstein series in `s`; theta series of
an ideal class. It returned Mathlib hits only, none on target. Then `grep -rli` on the TauCeti and Mathlib trees,
`git grep` on tau-track, `docs/` and `scripts/`, and `git grep origin/main` in morley-smith-formal.

| Need | Where | Status |
|---|---|---|
| `Q_ν`: Heine integral, `Q₀`, `Q₁`, recurrence, analytic in `ν`, decay, log singularity, hypergeometric form | TauCeti `Analysis/SpecialFunctions/Legendre/SecondKind.lean`: `Complex.legendreQ`, `legendreQ_zero`, `legendreQ_one`, `add_one_mul_legendreQ_add_one`, `analyticOnNhd_legendreQ`, `isBigO_legendreQ_rpow_atTop`, `isBigO_legendreQ_add_half_log_nhdsGT_one`, `legendreQ_eq_regularizedGaussHGFun` | have (its docstring uses GZ's Green function normalisation) |
| Upper incomplete gamma `Γ(a, x)` | TauCeti `Analysis/SpecialFunctions/IncompleteGamma/{Upper, Continuation}.lean` | have; Mathlib: none (0 files) |
| Holomorphic weight-1 Eisenstein series with characters, `q`-expansion, `M₁ = S₁ ⊕ E₁` | TauCeti `ModularForms/EisensteinSeries/WeightOne/`: `charE1MF`, `qExpansion_charE1MF_coeff_of_isPrimitive`, `isCompl_weightOneEisensteinSubspace_range_cuspToModFormCharSpace` | have (value at `s = 0` only) |
| Non-holomorphic `E*(z, s)` of weight 1 with character, its `s`-derivative | none in TauCeti or Mathlib (grep `nonholomorphic`, `realAnalyticEisenstein`: no hits on target) | **build**; template: TauTrack `Zeros/{RealEisenstein, EisensteinFourier, EisensteinFE, CoprimeEisenstein}` (weight 0, level 1, Poisson, continuation) |
| Theta series of `O_K` with nebentypus | TauCeti `ModularForms/ThetaSeries/{GeneralLevel, Nebentypus}.lean` (Hecke–Schoeneberg for even lattices) | have |
| Petersson product, trace adjoint | Mathlib `UpperHalfPlane.petersson`; TauCeti `ModularForms/Petersson/Trace.lean` (cusp forms) | have; extend to `Φ` of moderate growth |
| Rankin–Selberg unfolding | TauTrack `RankinSelberg/{Unfolding, CosetSum, Identity, Trace, Level11}` (level 1, trace to level 11) | template |
| Poincaré series, unfolding | TauTrack `ShimuraKohnen/{PoincareUnfold, PoincarePairing, PoincarePairingN}` (weight 19/2, level 1) | template |
| Holomorphic projection | Mathlib, TauCeti, TauTrack, msf: none. DeepMind PaperLib: `ModularForms/GrossZagierProjection.lean` (holomorphic projection, Sturm's formula; `docs/PAPERLIB-SCAN-2026-12-05.md`) | **build**; PaperLib is not ported |
| Sturm bound | TauCeti `ModularForms/SturmBound.lean` | have |
| Heegner forms and points | TauTrack `Heegner/CMPoints`; `Heegner/Level37` (`y_K = P` for `[37, 17, 2]`) | have |
| `L(37a1 ⊗ χ_{−7}, 1) ≠ 0` | TauTrack `Heegner/Level37Twist` (this round) | have |
| Gross–Zagier statements | TauCeti `EllipticCurve/CanonicalHeight/Rational.lean` (height normalisation remark only) | no formula |

## 5. To build (ours, no named input planned)

1. `GrossZagier/ThetaSeven.lean`: G1.1.
2. `GrossZagier/EisensteinOne.lean`: G1.2–G1.3. This is the largest piece: the weight-1 Whittaker functions and
   their `s`-derivative at 0, in closed form (`Γ(0, ·)` for `n < 0`).
3. `GrossZagier/RankinK.lean`: G1.4, with the Euler identity for `L_K`.
4. `GrossZagier/HolProj.lean`: G1.5–G1.6, generic in `N`.
5. `GrossZagier/KernelIntegrals.lean`: G1.7, the `Q_s` integrals.
6. `GrossZagier/Kernel37.lean`: G1.8.

## 6. Candidate named inputs and possible walls

- None is planned. Everything in §3 is classical analysis with the templates of §4.
- Two places may be heavy enough to ask the owner about before calling them walls:
  - the weight-2 holomorphic projection (the `s → 0` limit of the Poincaré pairing with the Eisenstein correction);
  - the continuation of `E*(z, s)` to `s = 0` at every cusp of `Γ₀(259)`.
- Neither is declared a wall.

## 7. The `D = −4` point (the main session's question)

- G1 is analytic and uses no Heegner point.
- With `K = ℚ(√−7)` throughout G1–G4:
  - `h = 1`, `u = 1`;
  - the Heegner hypothesis holds;
  - `L(E^{−7}, 1) ≠ 0` is proved (`Level37Twist`);
  - `y_K = P` exactly (H1).
- So no step of G1–G4 needs `y_K` at `D = −4` as a point. `D = −4` would enter only as a second check of G2–G3.
  - It has `u = 2` and even `D`, so GZ's genus factors change.
  - Its point is the value at the elliptic point `e₂`, which we have only as a limit.
- If that check is wanted, the clean statement is that the coordinate functions are meromorphic on `ℍ` and their
  values at `e₂` are the limits. We would raise it then.

## 8. Order of the Lean work (after the go-ahead)

1. G1.0 calibration script. It gates the rest.
2. `KernelIntegrals` (independent; TauCeti's `legendreQ` and incomplete gamma).
3. `ThetaSeven`.
4. `EisensteinOne`.
5. `RankinK`.
6. `HolProj`.
7. `Kernel37`.

Steps 2–3 can run in parallel with G2's archimedean local heights, which use the same `Q_{s−1}`.
