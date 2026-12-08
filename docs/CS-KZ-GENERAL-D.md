# CS-KZ-GENERAL-D: Kohnen–Zagier for `ΔE₆` beyond `D = −4`

Construction sheet, lane B round 15 (8 Dec 2026). The goal is

`c(|D|)²/⟨h, h⟩ = 8!/π⁹ · |D|^{17/2} · L(ΔE₆ ⊗ χ_D, 9)/⟨ΔE₆, ΔE₆⟩`

for fundamental `D < 0`, with `k = 9` (weight `19/2`, `S⁺_{19/2} = ℂh`, `h` the plus form of
`φ_{10,1}`). `D = −4` is STRUCTURES 1.208 (`PoincareAdjoint.kohnenZagierMinusFour`). Kohnen's
condition `(−1)^k D > 0` holds for every `D < 0` at `k = 9`.

## The chain at `D = −4`, piece by piece

| Piece | Files (lines) | Generic in `D`? |
|---|---|---|
| Siegel theta of `A₁ ⊕ U`, majorants, Poisson in one coordinate | KernelPoisson, KernelConvergence, ThetaKernel (1,278) | **yes** (untwisted) |
| Class weights, profile `twistG t`, `T`-law of the twisted kernel | KernelParity (217) | **yes** (`twistW`, `t = \|D\|`) |
| Twisted theta `twTheta`, Poisson along `c mod 4`, finite identity, `S`-law, Taylor coefficients | TwistPoisson (1,292) | **no** (below) |
| Lift density invariance, `z`-laws, integrability | LiftIntegral (521) | yes, given the kernel laws and bounds (stated for `twKerV`) |
| Unfolding of the lift: Borcherds form, `(0, n)`-terms, domination, `u`- and `v`-integrals | LiftUnfold, LiftDominate, LiftFourier, VIntegral (2,683) | **no**: built on the `D = −4` Borcherds form; `Ŵ(0, 0, n) = 2iχ₋₄(n)` |
| Lift = Shimura's sum, `Φh = C c(4)·ΔE₆` | LiftCusp, LiftWitness (620) | partly: `ShimuraPlus.shimuraLift_eq` (`A_t = c(t)·λ`) and `heckeAF_evTen` (`λ = ΔE₆`) are **generic in `t`**; the match of the integral with `A_t` is `D = −4` |
| Adjointness (Fubini on `𝒟ᵒ × 𝒟ᵒ`) | LiftAdjoint (726) | yes, given kernel bounds (stated for `twKer`) |
| `u`-integral of the adjoint: only `Δ(Q) = D²` survives | AdjointFourier (304) | nearly: `16 → D²`, `kerCv` generic |
| Orbits of discriminant `D²`: `[0, \|D\|, c]`, `c mod \|D\|` | AdjointUnfold (456) | **yes on the TauCeti side** (`Split.Classes`: `exists_smul_eq_splitTriangularForm_of_discrim_eq_sq`, stabiliser `±1`, any `s ≠ 0`); `wM4_zero_smul` → `genusChar_smul` |
| Birch's identity, shear, Gaussian | AdjointValue (438) | Birch: `g(χ₋₄) = 2i` → `g(χ_D)`, Mathlib's `gaussSum_mulShift_of_isPrimitive`; shear/Gaussian generic |
| Ray integral of `f ⊗ χ_D`, Fricke at level `D²` | AdjointRay (447) | mostly generic (`exists_norm_le_exp_of_le_im` on `Γ₁(N)`, S75 `TwistFricke`); `twistF` is `χ₋₄` |
| Central value as a series, functional equation | TwistCentral (740) | **yes**: `twistOne_chiD_functional_equation`, `L_twistOne_chiD_center` for fundamental `D` |
| Decay of `Φ*f` at `i∞` | AdjointDecay (586) | yes in the argument (`\|W\| ≤ 1`, `a = b = 0` part, `f` has no constant term); stated for `twKer` |
| Poincaré series `P₄`, unfolding, `β` | PoincareJacobi … PoincarePairing (3,116) | **seed `(n, r) = (1, 0)`**; `PlusPair`, `hasSum_pj_components`, `integral_strip_eq_fdo_tsum` generic |
| (p7), closing algebra | PoincareAdjoint (328) | yes once the pieces exist |

## What is `D`-specific, exactly

1. **The twisted kernel's `S`-law** (the crux). At `D = −4` the weight forces `b` even, and the
   Siegel theta at `τ/4` rescales by `√4 = 2` to `A₁`-thetas `θ_{1,0}, θ_{1,1}` at `τ`; the
   finite identity (`finite_identity`, `decide` over `a, d mod 4`, `b ∈ {0, 2}`) then matches the
   plus-space multiplier `ρ*`. For general `t = |D|`, Poisson along `c mod t` leaves a `b`-sum
   over `b mod 2t`: a vector of `A₁(t)`-thetas `θ_{t,ρ}`, `ρ mod 2t` (`2t` components), and the
   `S`-law needs **the χ_D-twist to intertwine the Weil representation of `⟨2t⟩ ⊕ U` with the dual
   Weil representation of `⟨2⟩`** (Bruinier–Ono 2013, Prop. 3.2; Alfes–Ehlen, twisted lattice
   thetas `[memory]`). For one `D` this is a finite identity in `ℤ[ζ_{4t}]` (a `decide` table on
   group-ring vectors). For all `D` it is a Gauss-sum computation of the genus character on
   `L/tL`: prime by prime (odd `p`: quadratic Gauss sums; `p = 2`: tables for `−4, ±8`), glued by
   CRT.
2. **The `(0, n)`-terms of the lift**: `Ŵ(0, 0, n) = g(χ_D)χ_D(n)`, giving the lift constant
   `C_D ∝ g(χ_D)`.
3. **Birch**: `Σ_{c mod |D|} χ_D(c) f(w − c/|D|) ∝ g(χ_D)·(f ⊗ χ_D)(w)`, so `b_D ∝ g(χ_D)`.
4. **The Poincaré seed** at `(n, r)` with `4n − r² = |D|`, `r ≡ D (mod 2)`:
   `e(nτ + rz) Σ_t e(t²τ + t(rτ + 2z))`; the Gaussian in `t` completes to `(t + r/2)² + |D|/4`.
   The component is `μ ≡ r (mod 2)` and the constant is `κ_D = Γ(17/2)/(π|D|)^{17/2}`.
5. **`β_D`**: `P_{|D|} = β_D h` with `β_D ∝ κ_D c̄_h(|D|)/⟨h, h⟩`. It may vanish (if `c(|D|) = 0`).
   The closing identity never divides by it: `c̄(|D|)·C_D c(|D|)⟨f, f⟩ = ⟨h, h⟩ b̄_D`.

**The sign of `g(χ_D)` cancels.** `b_D ∝ g` and `C_D ∝ g`, so the closing ratio carries
`ḡ/g = conj(g²)/|D| = D/|D|`. Only `g(χ_D)² = D` is needed (TauCeti:
`gaussSumOfPrimitiveRoot_primeDiscriminantChar_sq` and multiplicativity, or `decide` per `D`).
`L(ΔE₆ ⊗ χ_D, 9)` is real by `L_twistOne_chiD_center` (a real series); positivity
(`CentralNonvanishing`) is not used.

## Size and generality

The `D = −4`-specific code is about 11,800 lines. A version parametrised by `D` is of the same
order, roughly 10,000–14,000 new lines:

| Phase | Content | Size | Risk |
|---|---|---|---|
| A | Poincaré `P_{(n,r)}`, `⟨P_{\|D\|}, Y⟩ = κ_D c̄_Y(\|D\|)` for every `PlusPair`, `β_D` | 2,000–2,500 | low (mechanical) |
| B | twisted kernel for `χ_D`: weights from TauCeti's genus characters, Poisson along `c mod t`, `A₁(t)`-thetas, `S`/`T`-laws, Taylor coefficients, bounds | 2,500–4,000 | **high** (the intertwining identity) |
| C | lift side: density, Borcherds-form unfolding, `(0, n)`-terms, match with `A_t`, `Φ_D h = C_D c(\|D\|)ΔE₆` | 3,000–4,000 | medium |
| D | adjoint side: `Δ = D²`, split orbits, Birch with `g(χ_D)`, ray integral at level `D²`, decay, laws, (p7) | 2,500–3,000 | medium-low |
| E | closing identity | 300 | low |

**Is it uniform?** Every phase except B is uniform in `D` once parametrised: the `D = −4` proofs
use nothing special about `4` there except the constants. In B, `D = −4` is a degenerate case
(`√4` rational, `b` even); `D = −3, −7` (μ = 1) and `D = −8` (`b` even, `√8` irrational) all need
the `A₁(t)` route.

**Recommendation.** Parametrise everything by a *twist datum* for fundamental `D < 0`: the weights
`W^D_μ` (TauCeti's `binaryFormGenusChar`), `g(χ_D)` with `g² = D`, and the finite intertwining
identity of B as the one field proved per `D`. Instantiate first at `D = −3` (odd, `μ = 1`), then
`D = −4` (re-deriving 1.208), `−7`, `−8`. Then prove the intertwining identity for every
fundamental `D` (genus-character Gauss sums), which gives every `D < 0` at once. Order: A first
(uniform, certain, needed by every route), then B at `D = −3` (it decides the route), then C, D,
E.

## What to read

- Kohnen, *Math. Ann.* 271 (1985), §§1–2 (`D`-th kernel, plus space) `[memory]`.
- Kohnen–Zagier, *Invent. Math.* 64 (1981), §II `[memory]`.
- Gross–Kohnen–Zagier, *Math. Ann.* 278 (1987), §II.3 (`S_{D,r}`, twisted theta) `[memory]`.
- Bruinier–Ono, *Adv. Math.* 246 (2013), Prop. 3.2; Alfes–Ehlen, *Res. Math. Sci.* (2015)
  (twisted Siegel thetas, the intertwiner `ψ_Δ`) `[memory]`.
- Corpus: `Braiding/LatticeJacobi.lean` (`jtheta_S_smul`: Poisson with elliptic variable, TauCeti's
  `weilRep`), `Braiding/RankOnePlus.lean` (`dualRep N`, plus space at level `4N`),
  `ShimuraKohnen/ShimuraPlus.lean` (formal Shimura sum, generic `t`).

## Absence check (8 Dec 2026)

`octo` (scope `everything`) "genus character of binary quadratic forms" and "Gauss sum of a
quadratic character, Kronecker symbol of a fundamental discriminant": Mathlib `quadraticChar`,
`gaussSum*` (finite fields), no twisted theta. Listed `TauCeti/NumberTheory/BinaryQuadraticForm/
GenusCharacter/` (`Basic`, `PrimeDiscriminant`: `genusChar`, `genusChar_smul`),
`Multiquadratic/Quadratic/GenusCharacter/` (`BinaryForm`: `binaryFormGenusChar`,
`binaryFormGenusChar_smul'`), `Multiquadratic/FundamentalDiscriminant/Character.lean`
(`fundamentalDiscriminantChar`, primitive, quadratic), `NumberTheory/ThetaLift/` (Galois-side
windows and budgets, no Siegel thetas), `BinaryQuadraticForm/Split/Classes.lean` (split classes
for every `s ≠ 0`). `git grep genusChar` over `tau-track/TauTrack`, `docs`, `scripts` and
morley-smith-formal `origin/main`: only `Hub/` and `Zeros/` uses of `fundamentalDiscriminantChar`
and `PsiRankinSelberg/TwistTheta` (Eisenstein thetas). No Kohnen-twisted Siegel theta and no
genus-character Gauss sum on `L/tL` in any of them.

## Status at stop (8 Dec 2026)

**Done (committed in 74cb286, 12e723e, 2439bcc, 6c4d61f).** Phase A; `TwistDatum` with the
general `S`-law and `T`-law (`TwistGeneral`); the `D = −3` datum (`TwistMinusThree`); `D = −4`
recovered through the datum (`TwistMinusFour`); the Kohnen–Zagier datum `KDatum` with the generic
kernel laws (`TwistKernelD`), its `D = −3` instance `kdM3` (`KDatumMinusThree`), and the generic
lift `KDatum.shkLift` with its `SL₂(ℤ)`-invariance (`LiftIntegralD`).

**Built, uncommitted.**
- `ShimuraKohnen/LiftUnfoldD.lean` (builds): round 6 for any `KDatum`. It has:
  - the termwise `T`-law from the support with no table (`what_T`, `twTermD_T`);
  - `hasSum_twKerVD` (prefactor `y/√t`), `twKerTerm_S`/`_T` and `termDensity_smul`;
  - `liftDensity_eq_tsum_unfoldG` (factor `2y/√t`) and `shkLift_eq_strip`.
- `ShimuraKohnen/LiftZeroM3.lean` (builds). It has:
  - the `(0, n)`-term for any datum (`TwistDatum.twTermD_zero_n`);
  - the `D = −3` Gauss table `whatV_zero`, a `decide` table where `Ŵ_μ(0, b, n) = [b ≡ 3μ (6)] χ₋₃(n) i√3`;
  - `twTermM3_zero_n`, where both `h₀` and `h₁` survive;
  - the `J`-terms `tjF3` and `hasSum_tjF3`;
  - `iteratedDeriv_tjF3`, which lands in round 8's `VIntegral.dKer` at `w₀ = yn/√3`, `j = √3J/2`;
  - `norm_thetaIndexTerm_le`, `re_gauss3_le` and `norm_theta3_le`.

**Half-built (scratchpad only).** `norm_tjF3_le`. Its draft is in the lane-B scratchpad as `norm_tjF3_le_draft.lean`. The `mul_le_mul` nesting needs regrouping: `rw [mul_assoc]` regroups the product the wrong way.

**Next step.**
1. Finish `norm_tjF3_le`.
2. Prove the Cauchy bound on `|s| = πy²/12`, which gives `e^{−πy²n²/(4v)} e^{πy²/(48v)} e^{−3πJ²v/4}`.
3. Prove `hasSum_iteratedDeriv_tjF3`.
4. Prove `hasSum_termDensity_zero_n` with `hasSum_int_even_odd`: `J` even meets `h₀`, `J` odd meets `h₁`.
5. Port the `(n, J)`-family (LiftFourier). Its majorant is `|h₀| + |h₁|`, and it gives measurability and `∫|G_z| < ∞` directly. LiftDominate can be skipped.
6. Prove the `u`-integral picking `c(3J²)`. Write `h_μ = qser(resPart c (−μ mod 4))(τ/4)` and use the orthogonality of `integral_Ico_qser_mul`.
7. Evaluate `vKer_neg` at `w₀ = yn/√3`, `J' = √3J/2`, which gives `e^{−2πJny}`.
8. Match with `shimuraLift (λ+1) c 3`.
9. The adjoint at level 9.
10. Close with `P₃` (1.214).
