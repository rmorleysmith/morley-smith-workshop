# S73 — Singularities and blow-up: Navier–Stokes as moments (probe, modelling only)

Roadmap row S73 (4 Dec 2026; unparks S37). A probe: the Clay problem is not attacked and no progress
on it is claimed. Pursue only if the criterion in §5 is met.

## 1. What exists (searched 4 Dec 2026)

- **Our corpus** (`grep -rli "navier\|shell model\|dyadic\|blow-up\|blowup"` over `tau-track/TauTrack`,
  `docs`, `scripts`): hits only in `docs/ROADMAP.md` (S37, S73 rows), `docs/S43-PROGRESS.md`,
  `docs/S45-PROGRESS.md`, `docs/SIEGEL-EIGEN-ROUTE.md` (algebraic-geometry blow-ups, unrelated). No Lean
  on fluids, shell models or ODE blow-up. Nearest machinery: S45 Epstein zeta of lattices, S57
  derivations (`D_log = −d/ds`).
- **Mathlib** (octo `search query`: "Navier-Stokes equations", "finite time blow-up of ODE solution",
  "dyadic shell model energy cascade" — top hits unrelated: `NormedSpace.isVonNBounded_iff`,
  `ODE_solution_unique_of_mem_Icc_left`, `Dyadic.shiftLeft`; `grep -rl Navier Mathlib/` empty). ODE
  existence/uniqueness (`Analysis/ODE/`, Picard–Lindelöf, Gronwall) exists; no blow-up theorem.
- **TauCeti** (pin in tau-track, `grep -rli navier`): `Analysis/ODE/Gronwall/Power.lean` (Bihari power
  inequalities `y' ≤ C y^p`, upper bounds and the lifespan *lower* bound, cited for Leray's enstrophy
  bound), `Examples/Analysis/ODE/PowerDifferentialInequality.lean`, Sobolev files
  (`Ladyzhenskaya`, `GagliardoNirenberg/L2`, `Homogeneous`, `BesselPotential/TameProduct`,
  `AubinLions/WholeSpace`, `Poincare/Wirtinger/Divergence`). No Navier–Stokes equation, no shell model.
  The blow-up direction (`y' ≥ c y^p` ⇒ lifespan upper bound) is ours below.
- **physlib `FluidDynamics/`**: no local checkout (`find ~ -maxdepth 6 -type d -name FluidDynamics`
  empty); not checked. To read online before stage (a).

## 2. Stages and first Lean targets

- **(a) Energy and Sobolev moments on `T³`.** Galerkin truncation on `{k ∈ ℤ³ : |k| ≤ K}`; first target:
  the bilinear term `⟨B(u,u), u⟩ = 0` for divergence-free finite Fourier sums, giving Leray's energy
  identity `E' = −2ν ∑ |k|²|û_k|²` for the truncation. **Done 6 Dec 2026: §9.3.**
- **(b) Dyadic shell model.** Done in part (§4).
- **(c) Shell sums as Dirichlet/Mellin objects.** First target: for `e_n ≥ 0` supported on `n = λ^j`,
  the moment `M_s = ∑ λ^{2sj} e_j` as a Dirichlet series in `−2s` with abscissa `σ_c`; Lean: blow-up of
  `M_s` at time `t` ⇔ `σ_c(t) ≤ s` (moment blow-up is an abscissa crossing). Then log-periodic profiles
  ↔ poles on `s₀ + 2πiℤ/log λ`. **(i) done 6 Dec 2026: §9.1.**
- **(d) Bridges.** Recorded as conjectures C1–C4 in `docs/PHYSICS-LINKS.md` §A29.

## 3. Classical sources

- J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934).
- J. T. Beale, T. Kato, A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984).
- N. H. Katz, N. Pavlović, *Finite time blow-up for a dyadic model of the Euler equations*, Trans.
  AMS 357 (2005); A. Cheskidov, *Blow-up in finite time for the dyadic model of the Navier–Stokes
  equations*, Trans. AMS 360 (2008); earlier Desnyansky–Novikov (1974), Obukhov (1971).
- T. Tao, *Finite time blowup for an averaged three-dimensional Navier–Stokes equation*, J. AMS 29 (2016).
- D. Alpöge, T. Buckmaster, claim of 20 Nov 2026 (`github.com/tristanbuckmaster/navier-stokes`):
  blow-up for unforced NS via a backward discretely self-similar profile; conditional on an unreleased
  numerical certificate. **Unverified.**

## 4. Stage (b) result (Lean, `TauTrack/S73/DyadicShell.lean`, standard axioms)

Model `a_j' = λ^{j−1}a_{j−1}² − λ^j a_j a_{j+1}`, truncated at shell `N`.
- `sum_mul_field_eq_zero`: the flux `Φ_j = λ^j a_j² a_{j+1}` telescopes; the nonlinearity is energy-neutral.
- `energy_const`, `shell_sq_le_energy`: energy is constant along any solution; every shell is bounded by it.
- `lifespan_le_of_riccati`: `M' ≥ cM²`, `c, M(0) > 0` on `[0,T)` ⇒ `T ≤ 1/(cM(0))`.

**Unblocked 6 Dec 2026: §9.2** (the infinite model, a Riccati inequality for a linear moment).

**What blocked the full statement.** Finite truncations never blow up (bounded energy, finitely many
shells, so all moments are bounded). Blow-up needs the infinite system: existence of solutions in a
weighted `ℓ²`, differentiation of the infinite energy sum, and the Katz–Pavlović/Cheskidov estimate that
a moment obeys a superlinear inequality for positive data. That estimate is the analytic heart and is
not formalised. Next Lean target: the infinite model in `ℓ²` with positive data, energy *non-increasing*
(the anomalous dissipation of Cheskidov–Friedlander–Pavlović), then the moment inequality.

## 5. Promising?

S73 is worth pursuing if the Dirichlet/Mellin machinery gives something not already plain in physical
space, for instance: (i) a Lean theorem that a moment blow-up time equals an abscissa crossing of a
Dirichlet series built from the shells, with the energy as the value at `s = 0`; or (ii) the
`D_log`-derivation identity turning the flux telescoping into a Leibniz rule that *produces* the
Cheskidov inequality, rather than restating it; or (iii) the log-periodic poles of a discretely
self-similar profile computed for an explicit shell model and matched to its numerics. If after (c) the
Dirichlet language only renames sums, stop.

## 6. Round 2: particles on the orbifold, Noether charges (4 Dec 2026)

The owner asked to model the flow of particles on the orbifold itself, as the June corpus's
reservoir did, using the moments and Eisenstein series already in the workshop, and to bring in
Noether's theorem (angular momentum). Earlier work found: IDEAS-LOG 19 Nov 2026 (Noether: the
functional equation is a discrete symmetry with a conserved sign, the continuous symmetry is dilation,
Satake angles as rotations); S42 stage 3 (`θ_n` as the heat kernel of `ℂ/ℤ[i]` in angular-momentum
channel `n`, `gaussTheta_eq_zero`: only `4 ∣ n` survives); `Zeros/Eisenstein.lean` (`E₄_ρ`, `E₆_I`, the
zero sets are the orbits of `ρ`, `i`); `Zeros/EisensteinValues.lean` (`E*(i, s) = 4ζ(s)L(s, χ₄)`,
`E*(ρ, s) = 6(√3/2)^s ζ(s)L(s, χ₋₃)`); the June reservoir (Fugue `02-threads/architecture.md`:
gradient flow of `|F|²` on `ℍ`).

**Lean** (`tau-track/TauTrack/S73/NoetherOrbifold.lean`, standard axioms, outline in
`docs/PROOF-OUTLINES.md`). A free particle on `ℍ` with its three Noether charges
`N = ẋ/y²`, `A = (xẋ + yẏ)/y²`, `X = ((x² − y²)ẋ + 2xyẏ)/y²` (translation, dilation, parabolic):
- `chargeN_const`, `chargeA_const`, `chargeX_const`: conserved along every geodesic
  (`isGeodesic_vertical` is a witness that the hypothesis is satisfiable);
- `charge_form_eq_zero`: the particle lies on `N(x² + y²) − 2Ax + X = 0`; its path is the semicircle
  whose endpoints are the roots of the binary quadratic form `Q = Nτ² − 2Aτ + X`;
- `casimir_eq`: `A² − NX = (ẋ² + ẏ²)/y²`: the discriminant of the conserved form is the energy;
- `height_bound`: `N₀² y(t)² ≤ A₀² − N₀X₀` for all time: with bounded energy the height (the cusp
  moment) stays bounded unless `N = 0`, the run into the cusp;
- `charges_T`, `charges_S`, `casimir_T`, `casimir_S`: on the orbifold the charge is a binary quadratic
  form up to Gauss's `SL(2, ℤ)` action, and the energy (discriminant) is a true invariant;
- `angMomI_S`, `angMomRho_ST`: the angular momenta about the cone points, `J_i = N + X` and
  `J_ρ = N + A + X`, are fixed by the order-2 rotation at `i` and the order-3 rotation at `ρ`.

**What this gives the probe.** The sign of the Casimir sorts the charges into the three kinds of
element of `SL(2, ℝ)`: positive discriminant are moving particles (geodesics; closed ones on the
orbifold ↔ classes of integral indefinite forms, Gauss, Sarnak 1982); zero are runs into the cusp;
negative are rotations about a point (the CM points; integral ones counted with weight
`1/|stabiliser|` by Hurwitz's class number `H(n)`, the coefficients of Zagier's weight-3/2 Eisenstein
series, which S66's `H(n₀f²) = (2h/w)(μχ ⋆ σ₁)(f)` already computes). The discrete Noether rule at
the cone points is the same as the Eisenstein selection rule: a weight-`k` form at `i` is multiplied
by `i^k` under the rotation, so `E_k(i) = 0` unless `4 ∣ k` (`E₆_I`); at `ρ`, `E_k(ρ) = 0` unless
`6 ∣ k` (`E₄_ρ`).

**Honest limit, and where blow-up could live.** In two dimensions incompressible flow does not blow
up: vorticity is carried by the particles (Kelvin's theorem, which is Noether's theorem for the
relabelling symmetry of the particles; Arnold 1966, Salmon 1988), and smooth solutions are global
(Wolibner 1933, Yudovich 1963; Ladyzhenskaya for 2D Navier–Stokes). The orbifold `SL(2, ℤ)\ℍ` is two
dimensional, so it is a model for the conservation laws, not for blow-up. The natural
three-dimensional home is its unit tangent bundle `SL(2, ℤ)\SL(2, ℝ)` (Milnor: the complement of the trefoil
knot in `S³`), on which the geodesic flow of this file lives and where vortex stretching is possible.

**Next targets.**
1. Lean: the Hamiltonian (area-preserving) flow of a stream function `ψ` on `ℍ` for the hyperbolic area
   `dx dy/y²` is divergence-free, and `ψ = |F|²` for a modular `F` gives the June reservoir rotated by
   90°: particles circulate on the level sets of `|F|²` instead of sliding down to its zeros.
2. Lean: integral charges `(N, −2A, X) ∈ ℤ³` of discriminant `−n` modulo `SL(2, ℤ)`, weighted, equal
   `H(n)`; then the energy-level generating function is the weight-3/2 Eisenstein series of S66.
3. Moments: the Fourier coefficients of the non-holomorphic `E(z, s)` at the cusp are
   `|n|^{s−1/2}σ_{1−2s}(|n|)`, divisor moments; their Sobolev moments `∑ n^{2σ}|σ_a(n)|²n^{−w}` are
   Ramanujan's `ζ(w)ζ(w−a)ζ(w−b)ζ(w−a−b)/ζ(2w−a−b)` (1916), so moment finiteness is an abscissa
   (criterion (i) of §5).
4. The geodesic flow on `SL(2, ℤ)\SL(2, ℝ)` as the 3D frame for stage (a).

## 7. Round 3: genus two, where the depth and the singularities are (4 Dec 2026)

The owner's correction: the 2D orbifold cannot carry blow-up. The June step that gave depth was
genus two, with `E₈ × E₈` heterotic as the model, the Gaussian and Eisenstein fields together as
the setup, and the newform 11.4.a.a.

**What the June files did (read 4 Dec 2026).** `PythonAndVisualizations/hsln_genus2.py`: the state is
the period matrix `Z = diag(τ₁, τ₂)` on the diagonal slice of `ℍ₂`, with `F(Z) = F_A(τ₁)F_B(τ₂)`, so the
gradient flow decouples (two tasks, no cross-talk). `siegel.py`: the genus-2 Siegel theta of `E₈` by
representation numbers `r₂(T)`. Fugue `architecture.md`: "the off-diagonal opens a third dimension".
`dna.py` / Fugue `05-repro/newform114_eisenstein_congruence.py`: the DNA is LMFDB 11.4.a.a, `T₂`
polynomial `x² − 2x − 2`, coefficients in `ℚ(√3)`, and `a(n) ≡ σ₃(n) − σ₃(n/11) (mod 𝔭)`,
`𝔭 = (61, √3 − 8)`.

**The key fact.** The June diagonal `z = Z₁₂ = 0` is exactly the zero divisor of Igusa's `χ₁₀`: the
Humbert surface `H₁` of products `E_τ × E_τ′`, the separating degeneration of a genus-2 curve.
- Already in Lean: `S52/DiagonalVanishing.lean`, `apply_diag_eq_zero` (every degree-2 cusp form of
  weight `< 12` vanishes on the diagonal); `S52/DiagonalTwelve.lean`, `exists_apply_diag_eq`
  (weight 12 restricts to `c·Δ(τ)Δ(τ′)`); `Siegel/PhiTenForm.lean`, `chiTen` (Maass lift of
  `φ_{10,1} = −η¹⁸ϑ₁²`, `A(1,1,1) = 1`). So `chiTen` vanishes on the June diagonal, in Lean now.
- So the June genus-2 model ran on the zero divisor of `χ₁₀` itself (the divisor is `2H₁`, Mumford's `10λ = δ₀ + 2δ₁` on `M̄₂`; "diagonal" here means block-diagonal `Z`, `z = 0`, not the curve `Δ ⊂ E × E`); the off-diagonal `z` is the transverse
  (third complex) direction, and the coupling between the two tasks is the distance from the
  singularity.
- Classical (from memory, to check against sources): `χ₁₀(τ, z, τ′) = −4π²·Δ(τ)Δ(τ′)·z² + O(z⁴)`
  with Igusa's normalisation, so `1/χ₁₀` has a double pole along `H₁` with coefficient
  `1/(Δ(τ)Δ(τ′))`. `1/χ₁₀` is the genus-2 chiral measure of the bosonic string (Belavin–Knizhnik
  1986; Moore 1986) and the same `Ψ₁₀` sits in the denominator of the heterotic and superstring
  two-loop measures (D'Hoker–Phong 2002). In the `N = 4` string it generates quarter-BPS dyon
  degeneracies (Dijkgraaf–Verlinde–Verlinde 1997), and its double pole on `H₁` is a wall of marginal
  stability, where a bound state splits into two halves: the decoupled June tasks.
- `E₈ × E₈`: the genus-2 theta series of `E₈ ⊕ E₈` and `D₁₆⁺` agree (they first differ in genus 4, S72
  `J⁽⁴⁾ ≠ 0`), so at genus two the two heterotic lattices give the same measure.

**The field (terminology).** The "Gaussian and Eisenstein" setup is the biquadratic field
`ℚ(i, √−3) = ℚ(ζ₁₂)` (degree 4, not quadratic): the compositum of the Gaussian field `ℚ(i)` and the
Eisenstein field `ℚ(√−3)`, the S67 table. Its third quadratic subfield is `ℚ(√3)`
(`√3 = −i·√−3`), which is the coefficient field of 11.4.a.a. The congruence prime 61 is `≡ 1 (mod 12)`,
so it splits completely in `ℚ(ζ₁₂)`: mod 61, `i ≡ 11`, `√3 ≡ 8`, `√−3 ≡ 27`.

**Blow-up in this frame (modelling).** The singularity is transverse: a field built from `1/χ₁₀`
behaves like `z^{−2}` across `H₁`, and `χ₅` (the Gritsenko–Nikulin form with character, `χ₅² = χ₁₀`)
like `z^{−1}`. In the two real transverse dimensions, `∫|z|^{−2}` over a disc diverges
logarithmically: the `χ₅` field is exactly critical, the analogue of Leray's scaling. Conjecture
(PHYSICS-LINKS C8): the June two-task flow, driven off the diagonal, is a toy for a cascade into a
codimension-one polar divisor (`2H₁` for `1/χ₁₀`) with bounded energy in the tangential directions.

**Lean targets, in order.**
1. **Order two and the coefficient.** For a Jacobi form `φ` of weight `k`, even in `z`, with `φ(τ, 0) = 0`,
   `∂_z²φ(τ, 0)` has weight `k + 2` (differentiate the Jacobi law twice at `z = 0`; the factor
   `e(cmz²/(cτ + d))` contributes only against `φ(τ, 0) = 0`). For `χ₁₀`, each Fourier–Jacobi coefficient
   gives a weight-12 cusp form, so `∂_z²χ₁₀(diag(τ, τ′)) = c·Δ(τ)Δ(τ′)` (as in `DiagonalTwelve`), and
   `c ≠ 0` from `c(1, ±1) = 1` of `φ_{10,1}`. Consequence: `chiTen` vanishes to order exactly 2 on the
   June diagonal.
2. **Noether in genus two.** The charges of a free particle on `ℍ₂` (the moment map to
   `sp(4, ℝ)* ≅ so(3, 2)`, the genus-two-is-orthogonal key fact), their two Casimirs, and the
   involution `z ↦ −z` fixing `H₁`: the transverse parity is conserved.
3. **11.4.a.a on the genus-2 side.** Find, with sources, which genus-2 object 11.4.a.a feeds
   (candidate: a paramodular lift of level 11; to be checked, not assumed), and state the mod-61
   congruence in Lean by Sturm (Sturm's bound is in the corpus, S55 toolkit).

### 7.1 Target 1 done for the index-one slice (4 Dec 2026)

`tau-track/TauTrack/S73/DiagonalOrderTwo.lean` (standard axioms, no sorry; outline in
`docs/PROOF-OUTLINES.md`, "S73 round 3, target 1"):
- `hasSum_deriv2_fjCoeff`: `∂_z²φ_c(τ, z)` termwise, for every degree-2 Siegel form;
- `psi_modular`, `psiCusp`: if `φ_c(·, 0) = 0`, then `ψ_c = ∂_z²φ_c(·, 0)` is a level-one form of weight
  `k + 2`, a cusp form when `F` is; `deriv_fjCoeff_zero`: `∂_zφ_c(τ, 0) = 0` for even `k`;
- `chiTen_isCusp`: `χ₁₀` (the Maass lift `chiTen`) is a cusp form;
- `psi_chiTen_two`, `orderTwo_chiTen`: **`∂_z²φ_{10,1}(τ, 0) = −8π²Δ(τ)`**, so
  `φ_{10,1}(τ, z) = −4π²Δ(τ)z² + O(z⁴)`, with `−8π²Δ(τ) ≠ 0` on `ℍ`.

So the index-one Fourier–Jacobi coefficient of `χ₁₀` vanishes on the June diagonal to order exactly
two, with the transverse coefficient `Δ`. The constant `−8π²` comes from `A(1, ±1, 1) = 1` alone:
`(2πi)²·(1 + 1)`.

**Whole form done (4 Dec 2026, evening).** `tau-track/TauTrack/S73/DiagonalOrderTwoFull.lean` (standard
axioms, no sorry; outline steps 6–10 in `docs/PROOF-OUTLINES.md`):
- `slice_eq`, `hasSum_deriv_slice_one`, `hasSum_deriv_slice_two`: for every degree-2 Siegel form,
  `∂_z^jF(τ, 0, τ′) = Σ_c ∂_z^jφ_c(τ, 0)e^{πicτ′}` (`j = 1, 2`), termwise on the strip
  `|Im w| < min(Im τ, Im τ′)/4`;
- `D2_swap`, `D2_eq_K`: the swap `τ ↔ τ′` of `χ₁₀` makes `∂_z²χ₁₀(τ, 0, τ′) = KΔ(τ)Δ(τ′)`;
- `mC_even`, `psi_chiTen_even`: **every index at once**, `∂_z²φ_{10,n}(τ, 0) = −8π²τ(n)Δ(τ)`;
- `orderTwo_chiTen_diag`: **`χ₁₀(τ, 0, τ′) = 0`, `∂_zχ₁₀(τ, 0, τ′) = 0`,
  `∂_z²χ₁₀(τ, 0, τ′) = −8π²Δ(τ)Δ(τ′) ≠ 0`** at every point of the diagonal.

So `χ₁₀ = −4π²Δ(τ)Δ(τ′)z² + O(z³)` near `H₁` (the `z³` term vanishes too, since each `φ_c` is even
in `z`; that last step is not stated in Lean), and `1/χ₁₀` has a pole of order exactly two along the
whole June diagonal, with leading coefficient `−1/(4π²Δ(τ)Δ(τ′))`. This is the classical factorisation
of `χ₁₀` along `H₁` (Igusa 1962; Gritsenko–Nikulin 1997; the double pole of `1/Φ₁₀` in
Dabholkar–Murthy–Zagier). Our route: the Maass-lift coefficients `A(1, ±1, 1) = 1` give the index-one
slice; the `τ ↔ τ′` swap and `qExpansion_coeff_unique` spread it to every index. The corollary
`psi_chiTen_even` reads as a product formula for the `z²` Taylor coefficients,
`[z²qⁿp^m]χ₁₀ = −4π²τ(n)τ(m)`.

### 7.2 Cross-checks from the main roadmap session (4 Dec 2026, STRUCTURES 1.40)

- G5 (`Siegel/JacobiDimBound.lean`): the Taylor map `φ ↦ (φ(·,0), ∂_z²φ(·,0)) ∈ S_k × S_{k+2}`
  is injective in every weight, so vanishing on `z = 0` is forced exactly when `S_k = 0`: at
  `k = 10, 14`, not at `12` (`φ_{12,1}(τ,0) = 12Δ`). With `φ_{14,1} = φ_{10,1}E₄`
  (`Siegel/PhiFourteen.lean`) the weight-14 transverse coefficient is `−8π²ΔE₄`.
- The constant `−8π²` uses only `S₁₂ = ℂΔ` and `A(1,±1,1) = 1`. Combined with
  `φ_{10,1} = −η¹⁸ϑ₁²` it gives `ϑ₁′(0)² = 4π²η⁶`, Jacobi's derivative formula up to sign
  (classical link). Not formalised: it needs `fjCoeff chiTen 2 = phiTen`.

### 7.3 Target 2 done: Noether in genus two (4 Dec 2026)

`tau-track/TauTrack/S73/NoetherGenusTwo.lean` (standard axioms, no sorry; outline in
`docs/PROOF-OUTLINES.md`, "S73 target 2"). The model: a point `Z` of `ℍ₂` is its complex structure `J_Z`
(`Siegel/ComplexStructure.lean`), a particle is a curve `J(t)` with velocity `V`, and the geodesic
equation is `V̇ = JV²` (`IsCSGeodesic`).
- `charge_const`: **Noether**: the charge `μ = JV` is conserved. `eq_mul_exp`: it solves the motion,
  `J(t) = J₀exp(−tμ)`. `isCSGeodesic_mul_exp`: conversely every `J₀exp(tξ)` with `ξJ₀ = −J₀ξ` is a
  geodesic, so the solutions are exactly the classical geodesics of `Sp(4, ℝ)/U(2)` (Helgason, Ch. IV).
- `conj`, `charge_conj`: equivariance, `μ ↦ gμg⁻¹`.
- **The two Casimirs**: `charge_mul_self` (`μ² = V²`, the energy), `trace_charge_pow_const`,
  `trace_conj_pow`: `tr μ²` and `tr μ⁴` are conserved and invariant under the action.
- `charge_mem_sp`, `charge_eq_hamiltonianField`: `μ ∈ sp(4)`, and `μ` is the quadratic Hamiltonian of
  the symmetric matrix `K = Ĵμ`. **The charge of a particle on `ℍ₂` is a quaternary quadratic form**, with
  `Sp(4, ℤ)` acting by congruence on the orbifold. Round 2's genus-one charge `(N, A, X)` is the binary
  case, Gauss's forms.
- `commute_Peps_iff`: `J_Z` commutes with `P_ε = diag(ε, ε)`, `ε = diag(1, −1)`, exactly when `z = 0`.
- `stays_on_diagonal_iff`: **a particle through the June diagonal `H₁` stays on it for all time exactly
  when its transverse charge `μ − P_εμP_ε` vanishes.** So the zero divisor of `χ₁₀` is totally
  geodesic, and the transverse charge is the conserved quantity that couples the two June tasks.
- Examples: the June flat `Z(t) = i·diag(e^{at}, e^{bt})` (`flat_eq`) has transverse charge `0` and
  Casimirs `2(a² + b²)`, `2(a⁴ + b⁴)` (`trace_charge_flat_sq`, `trace_charge_flat_four`). Rotated by
  `R = (1 −1; 1 1)` it starts on `H₁`, leaves at once when `a ≠ b` (`rotated_leaves`), and so carries
  transverse charge (`transverseCharge_rotated_ne_zero`).

Classical: Siegel (*Symplectic geometry*, 1943) for `ℍ₂` as a symmetric space; the fixed set of an
isometry is totally geodesic. Not in Lean: the Siegel-coordinate form `Z̈ = −iŻY⁻¹Ż` of the geodesic
equation, and the fact that every compatible complex structure is some `J_Z`.

**Reading for the probe.** With target 1: a particle with no transverse charge stays inside the zero
divisor of `χ₁₀` forever, so the June two-task model is a closed sector. A particle with transverse
charge leaves it into `χ₁₀ ≠ 0`, where near `H₁` `χ₁₀ ≈ −4π²Δ(τ)Δ(τ′)z²`. The physical parallel is in
PHYSICS-LINKS C9.

**Next.** Target 3 (11.4.a.a on the genus-2 side). Possible extensions: the angular momentum about
the cone points of `Sp(4, ℤ)\ℍ₂` (for example `Z = i·1`, fixed by `P_ε`, the swap and `Ĵ`), and the
count of integral charges `K = Ĵμ` with given Casimirs up to `Sp(4, ℤ)`, the genus-two analogue of
round 2's target 2 (Hurwitz class numbers).

### 7.4 Target 3 done: 11.4.a.a, the prime 61, and its genus-two home (4 Dec 2026)

Lean, standard axioms, no sorry (outline in `docs/PROOF-OUTLINES.md`, "S73 target 3"; numerics
`scripts/numerics/s73_eleven_four_mod61.py`, integer asserts to `n = 400`). Notation:
`g = η(z)²η(11z)²`, `E₂* = E₂(z) − 11E₂(11z)`, all on `Γ₀(11)`.
- `S73/ElevenFourCongruence.lean`. `weight4_identity`:
  **`61·E₂*² = 50·E₄(z) + 6050·E₄(11z) + 8064·g² − 1728·g·E₂*`**, by Sturm's bound (`q⁰…q⁴`).
  `ten_dvd`: `h = (6g² − gE₂*)/10` has integer coefficients, and the step modulo 5 is the
  weight-2 congruence `a_n(g) ≡ σ*(n) (mod 5)` of 11a (`ElevenFive`). `congruence61`:
  **`h(n) + 8G₂(n) ≡ σ₃(n) − σ₃(n/11) (mod 61)`** for all `n ≥ 1`, where `G₂(n)` are the coefficients
  of `g²`. `fPlus_low`: `f = h + √3·g² = q + (1 + √3)q² + (−1 − 4√3)q³ + (−4 + 2√3)q⁴ + ⋯`, with
  `a₁₁ = −11`, as LMFDB 11.4.a.a.
- `S73/ElevenFourEigen.lean`. `cuspForm_span`: **`S₄(Γ₀(11)) = ℂg² + ℂgE₂*`**, by dividing a
  weight-4 cusp form by `g` (no zeros in `ℍ`, one step of vanishing at each cusp: the S52
  `EtaPairEigen` argument with weights `4 − 2`) into `M₂(Γ₀(11)) = ℂE₂* ⊕ ℂg`. `hk`, `coeff_hk`,
  `hk_comm`: the Hecke operators on `S₄(Γ₀(11))` (TauCeti), their coefficient formula with `d³`, and
  commutativity (TauCeti's Atkin–Lehner anti-involution). `hk_two_fS`: `T₂f_s = (1 + s)f_s` for
  `f_s = (6/10 + s)g² − (1/10)gE₂*`, `s² = 3`, by Sturm. `hk_fS`: **`Tₙf_s = a_n(f_s)f_s` for every
  `n ≥ 1`**: `Tₙf_s` lies in the `(1 + s)`-eigenspace of `T₂`, which is the line `ℂf_s`.
  Headline `eleven_four_eisenstein_61`: **the newform `f = f_{√3}` (11.4.a.a) has
  `a_n(f) = h(n) + √3·G₂(n)` and reduces, under `ℤ[√3] → 𝔽₆₁`, `√3 ↦ 8`, to `E₄(z) − E₄(11z)`**:
  `a_n(f) ≡ σ₃(n) − σ₃(n/11)` modulo `𝔭 = (61, √3 − 8)`. This is the June `dna.py` congruence.
- `S73/ElevenFourFricke.lean`. `correctedE2_fricke`: `E₂*(−1/(11z)) = −11z²·E₂*(z)`, the same law as
  `g` (the correction terms of `E₂` cancel). `normalizedFrickeOperatorCusp_fS`: **the Fricke
  eigenvalue of 11.4.a.a is `+1`**; `frickeCompletedL_fS_four_sub`: **`Λ₁₁(4 − s) = Λ₁₁(s)`**, root
  number `+1` (TauCeti's functional equation for Fricke eigenvectors).

**The prime.** `61 = (11⁴ − 1)/240 = (11⁴ − 1)·|B₄|/8`. Dummigan–Fretwell (J. Number Theory 143
(2014), Theorem 1.1) prove that for `ℓ > 3` with `ord_ℓ((p^k − 1)B_k/2k) > 0` there is a normalised
eigenform in `S_k(Γ₀(p))` with `a_q ≡ 1 + q^{k−1} (mod λ)` for all primes `q ≠ p`; `(p, k, ℓ) =
(11, 4, 61)` is a case, and 11.4.a.a is the only candidate. At weight 2 the same expression
`(11² − 1)/24 = 5` is Mazur's prime for 11a, and the Lean proof uses the weight-2 congruence to make the
weight-4 lattice integral.

**The genus-two home (sources read 4 Dec 2026).** The candidate of target 3, a paramodular lift of
level 11, does not exist holomorphically. Berger–Klosin (arXiv:2003.11822, §4.2, citing Schmidt,
J. Reine Angew. Math. 604 (2007)): for `f` of weight `2k − 2` a holomorphic Saito–Kurokawa lift
exists on `Γ₀⁽²⁾(N)` only for `k` even and on `K(N)` only when the sign of `f` is `−1`. Here `k = 3`
and the sign is `+1` (proved above). For the generic (non-holomorphic) member of the packet the
conditions are reversed (Berger–Klosin, same paragraph),
and 11.4.a.a meets both. (Ibukiyama's weight-3 dimension formulas give `S₃(K(11)) = S₃(Γ₀⁽²⁾(11)) = 0`,
as reported by the 4 Dec source search; not re-read.)

Where 11.4.a.a does enter genus two: Dummigan–Pacetti–Rama–Tornaría, *Quinary forms and paramodular
forms* (arXiv:2112.03797). Example 9.5 lists it in `S₄^{new,+}(11)` (sign `+1`) among
the forms contributing to the quinary/paramodular space `M_{0,0}(K̂(385))`. Example 9.2 lists the
rational Yoshida lifts `(35.2.a.a, 11.4.a.a)` and `(35.2.a.b, 11.4.a.a)`. Theorem 11.5 is a Harder-type
congruence modulo a prime above 61 for a paramodular `F ∈ S_{7,2}(P(5))` and `g = 5.14.a.b`. Its proof
builds the Yoshida lift from 11.4.a.a and notes `11⁴ ≡ 1 (mod 61)`. So 11.4.a.a feeds a Yoshida lift,
and it stands in for the Eisenstein series exactly because of the congruence proved here: their
level-raising condition (Question 11.4, `q^{j+2} ≡ 1 (mod ℓ)` with `q = 11`, `j = 2`) is `61 ∣ 11⁴ − 1`,
the Dummigan–Fretwell condition at `(11, 4)`.

**Reading for the probe.** A Yoshida lift is endoscopic: its spinor `L`-function is the product of two
`GL₂` `L`-functions. In genus two it is the arithmetic form of the June decoupling `F(Z) = F_A(τ₁)F_B(τ₂)`
on the diagonal, the two-task model (PHYSICS-LINKS C10).

**Next.** Possible: the Hecke eigenvalue table of `f` modulo `𝔭` as a Galois statement
(`ρ̄_f^{ss} ≅ 1 ⊕ χ₆₁³`), the second embedding `f_{−√3}` (it reduces to `E₄` modulo `(61, √3 + 8)`), and
the analogous congruence for the S52 `η`-pairs at weight 4 (level 5, `(5⁴ − 1)/240 = 13/5`;
done, §7.5).

### 7.5 Level 5: 5.4.a.a ≡ E₄ modulo 13 (4 Dec 2026)

The S52 `η`-pair `f = η(z)⁴η(5z)⁴ = q − 4q² + 2q³ + 8q⁴ − 5q⁵ + ⋯` is the newform 5.4.a.a
(`dim S₄(Γ₀(5)) = 1`, S52's `finrank_cuspForm_etaPair`). Proved in Lean (standard axioms only):

- `S73/FiveFourCongruence.lean`. `etaPairChar_five`: the character `d ↦ (−1/d)⁴(5/d)⁴` is trivial, so
  `f ∈ S₄(Γ₀(5))`. `weight4_identity`: **`13·E₂*² = 8·E₄(z) + 200·E₄(5z) + 576·f`** with
  `E₂* = E₂(z) − 5E₂(5z)`, by Sturm's bound (`4·6/12 = 2`: compare `q⁰, q¹, q²`). `congruence13`:
  **`a_n(f) ≡ σ₃(n) − σ₃(n/5) (mod 13)`** for every `n ≥ 1`. `newform5_vals`: `a₁, …, a₅`.
- `S73/FiveFourFricke.lean`. `f5_fricke`: `f(−1/(5z)) = 25z⁴f(z)` (from `η(−1/u)² = −iuη(u)²` at
  `u = 5z` and `u = z`); `normalizedFrickeOperatorCusp_f5`: **Fricke eigenvalue `+1`**;
  `frickeCompletedL_f5_four_sub`: **`Λ₅(4 − s) = Λ₅(s)`**, root number `+1`.
- Numerics: `scripts/numerics/s73_five_four_mod13.py` (integer asserts to `n = 400`, with the Hecke
  recursions). A split-point evaluation of `Λ₅` (scratch, floats not asserted) agrees: only `w = +1`
  makes `Λ₅` independent of the split point, and `Λ₅(2) ≈ 0.052`, so `L(f, 2) ≠ 0`.

**The two levels side by side.**

| | level 5 | level 11 |
|---|---|---|
| newform | 5.4.a.a, coefficients in `ℚ` | 11.4.a.a, coefficients in `ℚ(√3)` |
| `dim S₄(Γ₀(p))` | 1 | 2 |
| `(p⁴ − 1)/240` | `13/5` | `61` |
| prime | `13` | `(61, √3 − 8)` |
| `p² mod ℓ` | `25 ≡ −1` | `121 ≡ −1` |
| identity | `13E₂*² = 8E₄ + 200E₄(5z) + 576f` | `61E₂*² = 50E₄ + 6050E₄(11z) + 8064g² − 1728gE₂*` |
| weight-2 input | none (`S₂(Γ₀(5)) = 0`) | Mazur's 5 for 11a makes `h` integral |
| `a_p` | `−5 ≡ 5³` | `−11 ≡ 11³` |
| Fricke sign, root number | `+1`, `+1` | `+1`, `+1` |
| genus two (DPRT) | Theorem 11.6, `5⁴ ≡ 1 (mod 13)` | Theorem 11.5, `11⁴ ≡ 1 (mod 61)` |

In both columns `ℓ ∣ p² + 1`: `ℓ` divides `p⁴ − 1 = (p² − 1)(p² + 1)` but not `p² − 1` (`24`, `120`),
so `p` has order exactly 4 modulo `ℓ`.

**Genus two.** Dummigan–Pacetti–Rama–Tornaría (arXiv:2112.03797), Theorem 11.6 (`N = 42`, `k = 3`,
`j = 2`, `ℓ = 13`, `g = 42.6.a.d`): `λ_F(p) ≡ a_p(g) + p + p⁴ (mod 13)` for the paramodular
`F ∈ S_{3,2}(P(42))`, proved with the Yoshida lift built from 5.4.a.a at paramodular level `5·42`; the
level-raising condition `q^{j+2} ≡ 1 (mod ℓ)` (their Question 11.4) is `5⁴ ≡ 1 (mod 13)`. So the two
Eisenstein congruences proved in S73 are exactly the inputs of their Theorems 11.5 and 11.6.

**The sign label, traced (4 Dec 2026).** DPRT Example 9.5 lists `S₄^{new,−}(5) = {5.4.a.a}` (case
`D₋ = 5`, `D₊ = 77`, `d₋ = 1`). The label is defined in their Proposition 9.4: a Saito–Kurokawa lift
`ι_{d₋}(g)` into `M_{b,b}(K̂(D))` comes from a newform `g` whose **global root number** (the `GL₂` sign of
the functional equation of `L(g, s)`) is `−(−1)^{ω(d₋)}`, so `−1` for `d₋ = 1` and `+1` for `d₋ = 5`. The
same convention is used in their §11.1 (`N = 61`: sign `ε₆₁ = −1`, so the lift is `ι₁(g)`), and it is
the paramodular rule of Schmidt (holomorphic lift to `K(N)` iff sign `−1`). It is not a local
Jacquet–Langlands sign. Those appear separately in their Lemma 10.1 (`e_p = −ε_p` at `p | D₋/d₋`) and
do not enter the label.

Against that rule, every newform of weight 4 and level dividing 385 (`scripts/numerics/
s73_dprt_example95_signs.py`: Atkin–Lehner signs exactly from PARI; LMFDB's API returned the same signs,
with analytic rank 1 exactly where the root number is `−1`):

| `N` | label | rule gives | Example 9.5 prints |
|---|---|---|---|
| 1, 7, 11, 77 | `+` (`d₋ = 5`) | `∅`, `{7.4.a.a}`, `{11.4.a.a}`, `{77.4.a.a, d, e}` | the same |
| 35 | `−` (`d₋ = 1`) | `{35.4.a.a}` | the same |
| 385 | `−` | `{385.4.a.b, e, h, i, j, l}` | the same |
| 5 | `−` | `∅` (5.4.a.a has root number `+1`) | `{5.4.a.a}` |
| 55 | `−` | `{55.4.a.a, 55.4.a.b}` (root number `−1`, rank 1) | `∅` |

No single sign convention reproduces all eight printed lines. The root-number rule reproduces six,
including the fourteen-orbit level 385 exactly. The lines for levels 5 and 55 do not match
Proposition 9.4, and for level 5 the root number `+1` is proved here in Lean
(`frickeCompletedL_f5_four_sub`). Read with Proposition 9.4, 5.4.a.a gives no Saito–Kurokawa lift into
`M_{0,0}(K̂(385))`, and 55.4.a.a, 55.4.a.b do. Theorems 11.5 and 11.6 are not affected: there 11.4.a.a and
5.4.a.a enter Yoshida lifts (Proposition 9.1), which carry no sign condition. Read: arXiv:2112.03797v1
(the only arXiv version); a journal version, if any, not checked.

### 7.6 The Galois side: `ρ̄^{ss} ≅ 1 ⊕ χ̄³` at levels 5 and 11 (4 Dec 2026)

The congruences of §7.4–7.5 say `a_q(f) ≡ 1 + q³` at the good primes. On the Galois side this is
the classical statement that the residual representation of `f` has the semisimplification of
`1 ⊕ χ̄³`, `χ̄` the mod-`ℓ` cyclotomic character: Swinnerton-Dyer, LNM 350 (1973), for `τ` and the
primes `2, 3, 5, 7, 23, 691`; Ribet, Invent. Math. 34 (1976), for the weight-`k` Eisenstein
congruence behind Herbrand's converse. The deduction is Chebotarev plus Brauer–Nesbitt. Both are in
TauCeti, so it runs in Lean (`S73/EisensteinGalois.lean`, standard axioms only).

**Setting.** `L/ℚ` finite Galois containing a primitive `ℓ`-th root of unity `ζ`, `χ̄ = hζ.autToPow ℚ`,
`E = 1 ⊕ χ̄³` (`eisRep`, a product of TauCeti's lines `ofLinearCharacter`, hence semisimple), and
`ρ` any representation of `Gal(L/ℚ)` on a finite-dimensional `𝔽_ℓ`-space. `FrobCondition L ρ a S`:
at every prime `q ∉ S` unramified in `L`, every arithmetic Frobenius above `q` acts with
characteristic polynomial `X² − ā_q X + q³`. Deligne's `ρ̄_f` (Sém. Bourbaki 355, 1969) factors
through such an `L` and satisfies the condition with `S = {ℓ, N}` (Eichler–Shimura); that existence is
cited, not formalised. Neither Mathlib nor TauCeti attaches Galois representations to modular forms
(octo and grep, 4 Dec 2026).

**Proved.**

- `charpoly_eq_of_frobCondition`: under `ā_q = 1 + q³` (`q ∉ S`, `ℓ ∈ S`), **every** `g` acts on `ρ`
  with `charpoly = (X − 1)(X − χ̄(g)³)`. Chebotarev (`infinite_frobeniusPrimeSet`) puts `g` at a
  Frobenius above a prime outside `S`; there `χ̄(Frob_q) = q` (`autToPow_eq_absNorm`), and the
  Hecke polynomial factors (`heckePoly_eq`).
- `frobCondition_iff`: under the same congruence, **`FrobCondition L ρ a S ↔ ρ^{ss} ≅ 1 ⊕ χ̄³`**
  (Brauer–Nesbitt, `nonempty_equiv_semisimplification_iff_charpoly_eq`, and `E^{ss} ≅ E`). The
  converse direction makes `frobCondition_eisRep` (`E` itself satisfies the condition) the witness.
- `five_four_galois`: `ℓ = 13`, `a = a_n(5.4.a.a)`, `S ∋ 5, 13`, from `congruence13`.
- `eleven_four_galois`: `ℓ = 61`, `ā_n = h(n) + 8G₂(n)`, the reduction of
  `a_n(11.4.a.a) = h(n) + √3G₂(n)` modulo `(61, √3 − 8)` (residue field `𝔽₆₁`), `S ∋ 11, 61`, from
  `congruence61`.
- `heckePoly_five`, `heckePoly_eleven`: `X² − ā_q X + q³ = (X − 1)(X − q³)` at the good primes.

**Next.** Ribet's lemma: a suitable lattice makes `ρ̄_f` a non-split extension of `1` by `χ̄³` (or
the reverse). Dummigan–Fretwell (JNT 143, 2014) call these congruences of *local origin*: the modulus
divides the Euler factor `p⁴ − 1` at `p`, not a Bernoulli number. The lattice argument is in TauCeti
and, without its hypothesis of distinct characters, in §7.7. What the extension class is here is not
formalised.

### 7.7 Ribet's lemma by the lattice walk (5 Dec 2026)

**What exists.** TauCeti proves Ribet's lemma in Ribet's form
(`TauCeti.exists_stable_lattice_nonsplit_reduction`, `RepresentationTheory/Continuous/RibetLattice.lean`):
`ρ : G → GL₂(K)` continuous and irreducible, `G` compact, `A` henselian with `K`'s unit ball as image,
characteristic polynomials reducing to `(X − χ)(X − ψ)` with **`χ ≠ ψ`**. Its proof diagonalises one
`ρ(g₀)` with `χ(g₀) ≠ ψ(g₀)` by Hensel's lemma. TauCeti also has Bellaïche–Chenevier's reducibility
ideals (`RingTheory/GeneralizedMatrixAlgebra/Reducibility.lean`) and the machinery of Ribet's method
(`RibetElement`, `Cocycle/Ribet`). Searched 5 Dec 2026: octo over Mathlib, grep over TauCeti and
the corpus for `Ribet`, `nonsplit`, `stable lattice`, `Bellaïche`.

For S73 the characters are `1` and `χ̄³`, distinct for `ℓ = 13, 61` (`χ̄` is onto `𝔽_ℓˣ`, and
`ℓ − 1 ∤ 3`). So TauCeti's lemma already covers our case once `ρ_f` is given.

**Our route** (`S73/RibetWalk.lean`, standard axioms only). This is Bellaïche's tree argument
(Rend. Sem. Mat. Univ. Padova 109 (2003), via the Bruhat–Tits building) in rank two, written in
matrices. `O` is any DVR with uniformiser `ϖ`; `G` is any monoid; `ρ : G → M₂(O)` has
upper-triangular reduction. There is no topology, no completeness and no condition on the
characters.

- **The defect quadratic** `Q_g(Y) = b_g + Y(a_g − d_g) − c_g Y²` (`defect`, linear in the matrix).
  `Q_g(Y) = 0` iff the line `(Y, 1)` is `ρ(g)`-stable (`defect_eq_zero_iff`), iff `Y` is a fixed
  point of the Möbius map `Y ↦ (aY + b)/(cY + d)`.
- **The walk.** The lattice `P_{n,Y}O²`, `P_{n,Y} = (ϖⁿ Y; 0 1)`, is stable iff `ϖⁿ ∣ Q_g(Y)` for every
  `g` (`Good`, `walkRep`, `conj_walkRep`). These lattices are the vertices at distance `n` along the
  ray of the Bruhat–Tits tree towards the end `Y`. A good `Y` is a common fixed point of all `ρ(g)` to
  precision `ϖⁿ`.
- `good_succ`: if the reduction at depth `n` splits (`β̄ = x̄(d̄ − ā)`), then `Y + ϖⁿx` is good at depth
  `n + 1`. `pow_dvd_of_good`: depth `n` forces `ϖⁿ ∣ b` whenever `b·E₀₁ ∈ O-span ρ(G)`, since
  `Q_{E₀₁} = 1`. So the walk stops.
- `ribet_lemma`: a lattice with non-split upper-triangular reduction and the same diagonal `ā, d̄`.
  `ribet_lemma_swap`: the other order, through `P₀ = (0 1; ϖ 0)`. `ribet_lemma_both`: both orders.
  `ribet_lemma_of_span_eq_top`: both, from `K[ρ(G)] = M₂(K)` (clearing denominators,
  `exists_smul_mem_span_of_span_eq_top`).
- `exists_triangular`, `ribet_lemma_of_stable_line`: the usual hypothesis. If `ρ̄` fixes a line `k v`
  with character `χ`, a shear `(1 0; y 1)` or the flip `(0 1; 1 0)` in `GL₂(O)` makes the reduction
  triangular with `χ` in the corner. With `K[ρ(G)] = M₂(K)`, a non-split lattice then exists with `χ`
  as sub, and another with `χ` as quotient (`fullRank_conj` carries the span hypothesis across).
- `resSplit_iff`: "split" means the reduced matrices share an eigenvector `(x̄, 1)` off `k e₀`. So
  "non-split" means `k e₀` is the only stable line of the reduction.
- **Witnesses.** The Iwahori monoid (`iwahori_hyps`) and the principal congruence monoid
  (`principal_hyps`) satisfy every hypothesis. In the second both residual characters are trivial.
  `principal_ribet` is then a non-split extension of `1` by `1`, a case Ribet's form excludes.

**Relation to the two forms.** Our hypothesis `b·E₀₁ ∈ O-span ρ(G)` (equivalently
`E₀₁ ∈ K[ρ(G)]`) is weaker than absolute irreducibility, but we assume an integral model with triangular reduction is given. TauCeti derives
that model from compactness and Hensel. For `ρ_f` the chain would be:
1. Deligne's `ρ_f` (cited);
2. a stable lattice (TauCeti's `StableLattice`);
3. `ρ̄^{ss} ≅ 1 ⊕ χ̄³` (§7.6);
4. a basis with triangular reduction (`exists_triangular`);
5. `ribet_lemma_of_stable_line`, which gives a non-split extension of `χ̄³` by `1` and one of `1` by
   `χ̄³`.

Only steps 1 and 2 (and the profinite bookkeeping between them and §7.6) are outside this file.

Abstracts read 5 Dec 2026, bodies not read: Ophir–Weiss, arXiv:2111.01559 (Res. Math. Sci. 11
(2024), art. 9), an optimal Ribet lemma for `GL₂` modulo prime powers; Sudarshan, arXiv:2610.19434
(§7.8).

### 7.8 Genus two: Ribet's lemma for the Siegel parabolic (5 Dec 2026)

`S73/SiegelWalk.lean`, standard axioms only. The walk of §7.7 with matrices in place of numbers.
Blocks are taken over `n ⊕ m`, `M = (A B; C D)`, and the reduction is block upper triangular
(`C̄ = 0`), so it has a sub of rank `|n|`. For `GSp₂ₗ` (`n = m = l`, `ρᵀJρ = νJ`) that sub is
Lagrangian and the reduction lies in the Siegel parabolic.

- **The Riccati defect** `R_M(Y) = B + AY − YD − YCY` (`riccati`). The graph of `Y`, the column span
  of `(Y; 1)`, is `M`-stable iff `R_M(Y) = 0` (`riccati_eq_zero_iff`). Equivalently, `Y` is a fixed
  point of Siegel's Möbius action `Z ↦ (AZ + B)(CZ + D)⁻¹`. `R` is linear in `M` and quadratic in `Y`
  (a matrix Riccati equation). For `|n| = |m| = 1` it is the defect quadratic of §7.7, and
  `R_{(0 E; 0 0)} = E` for every `Y`.
- **The walk.** For `P = (ϖᵉ·1 Y; 0 1)` we have `P⁻¹MP = (A − YC, R/ϖᵉ; ϖᵉC, CY + D)`. The lattice
  `P·O^{n⊕m}` is stable iff `ϖᵉ ∣ R_g(Y)` for every `g` (`Good`, `walkRep`, `conj_walkFun`).
  - The reduction there splits iff some complement of the sub is stable. Every complement is a graph
    `graph X̄`, and stability is the Sylvester equation `β̄ + Ā′X̄ − X̄D̄′ = 0` (`ResSplit`).
  - If it splits, `R(Y + ϖᵉX) = ϖᵉ(β + A′X − XD′) − ϖ²ᵉXCX ≡ 0 (mod ϖᵉ⁺¹)`, using `C = ϖC₀`
    (`good_succ_of`, `good_succ`).
  - Linearity bounds the depth: `ϖᵉ ∣ b` whenever `b·(0 E_{ij}; 0 0)` lies in the `O`-span
    (`pow_dvd_of_good`).
  - Hence `block_ribet`: a non-split reduction with the same diagonal blocks.
  - `block_ribet_of_span_eq_top` gets the span hypothesis from `K[ρ(G)] = M(K)`.
- **Symplectic.** `P` is a similitude, with factor `ϖᵉ`, iff `Yᵀ = Y` (`latMat_symplectic`,
  `latMat_symplectic_iff`; Lagrangian graphs are the symmetric matrices, as in Siegel's *Symplectic
  geometry*, Amer. J. Math. 65 (1943)). Then the walk stays in `GSp₂ₗ(O)` with the same `ν` (`symplectic_of_conj`).
  - The reduced walk satisfies `ĀᵀD̄ = D̄ᵀĀ = ν̄` and `D̄ᵀβ̄ = β̄ᵀD̄` (`walkFun_reduced`). These relations
    make the Sylvester equation transpose invariant (`transpose_solves`): `graph X̄ᵀ` is the symplectic
    orthogonal of `graph X̄`.
  - For `2 ≠ 0` in `k`, the average `(X̄ + X̄ᵀ)/2` is a symmetric solution, that is, a Lagrangian stable
    complement. It lifts to a symmetric matrix through a fixed section of `O → k` (`lift`,
    `lift_transpose`).
  - So the walk through symmetric `Y` continues while any complement is stable (`symplectic_step`).
    It stops at a lattice that is self-dual up to `ϖᵉ`. There the reduction is a non-split
    extension of the quotient (the `ν̄`-twisted dual of the sub) by the Lagrangian sub
    (`siegel_ribet`, and `siegel_ribet_of_span_eq_top` for `ρ ⊗ K` absolutely irreducible).
- **Witness.** The Siegel congruence monoid `{M ∈ Sp₂ₗ(O) : C̄ = 0}`, the monoid behind `Γ₀⁽ˡ⁾(ϖ)`,
  satisfies every hypothesis with `ν = 1` and `b = 1`, since `(1 E_{ii}; 0 1)` lies in it
  (`siegelMonoid_hyps`, `siegel_ribet_witness`).

**Relation to the literature.**
- Sudarshan, *Symplectic extension graphs and Ribet's lemma*, arXiv:2610.19434 (Oct 2026; abstract
  read 5 Dec 2026, body not read). It treats `ρ : G → GSp₂ₙ(ℤ_p)` for `p` odd, irreducible and
  residually multiplicity-free. Its graph has the residual factors as vertices and non-split
  extensions realised by stable symplectic lattices as edges, and it finds paths in that graph
  through the Bruhat–Tits building of `GSp₂ₙ(ℚ_p)`.
- §7.8 is the two-block (Siegel) case written in matrices. It works over any DVR with `2 ≠ 0` in
  `k` (the analogue of `p` odd), for any monoid, with no multiplicity condition, but for one
  Lagrangian sub only.
- Bellaïche (2003) is the `GLₙ` building argument (§7.7).
- What exists: TauCeti has Ribet's `GL₂` form (`RibetLattice.lean`), `SymplecticMultiplier.lean`,
  `SiegelTransvection.lean` and `TauCeti.GSp`, but no stable-lattice statement for `GSp`.
  - Searched 5 Dec 2026: grep over TauCeti for `Ribet`, `Lagrangian`, `Riccati`, `Klingen`, `GSp` and
    `Siegel parabolic`, and the `TauCeti/LinearAlgebra/Matrix/` listing.
  - Also octo over Mathlib for a block or symplectic Ribet lemma (top hit
    `SymplecticGroup.fromBlocks_mem_iff`).

**Next shapes.** The Klingen parabolic stabilises an isotropic line, so the residual shape there is
`1 + 2 + 1`, the shape met by Saito–Kurokawa-type congruences. It is done in §7.9: the walk stays
two-block (the line against the rest), and its lattices are paramodular. §7.9 also settles which
parabolic carries the genus-two side of §7.4–§7.5: the Klingen shape.

### 7.9 Genus two: the Klingen parabolic and paramodular lattices (5 Dec 2026)

Lean: `TauTrack/S73/KlingenWalk.lean`, standard axioms only (`klingen_ribet`,
`klingen_ribet_of_span_eq_top`, `klingen_ribet_witness_genusTwo`, `paraLat_gram`, `para_shape`,
`resSplit_iff_decouple`).

**Setting.**
- Coordinates are `(e₀ | W | e_∞)`: the line, the middle, the dual line. The Klingen form is
  `kForm J₀ t = (0 tE; −tEᵀ J₁)` with `E = (0 ⋯ 0 1)` and `J₁ = (J₀ 0; 0 0)`, so `⟨e₀, e_∞⟩ = t`
  and `J₀` (alternating, unimodular) sits on the middle. For genus two, `W = Fin 2` and
  `J₀ = (0 1; −1 0)` (`genusTwo_J₀`).
- The Klingen parabolic is the stabiliser of the isotropic line `k·e₀`, hence also of `e₀^⊥`. A
  residually Klingen `ρ` is the two-block case of §7.8 with `n = {e₀}` and `m = W ⊕ {e_∞}`. The walk is
  `block_ribet`'s, unchanged. What is new is what its lattices are.

**The lattices are paramodular.**
- `latMat_gram`: the lattice `(ϖᵉ Y; 0 1)` has Gram matrix `(0 ϖᵉE; −ϖᵉEᵀ J₁ + YᵀE − EᵀY)`.
- For a line, `Y = (x, z)` and `YᵀE − EᵀY = (0 xᵀ; −x 0)`. The unipotent `(1 v; 0 1)` with
  `v = −J₀⁻¹xᵀ` fixes `E` and removes it, because `vᵀJ₀v = 0` (`corr_gram`, `alt_quad`).
- Hence `paraLat_gram`, **for every `Y`**: in the adapted basis the lattice has Gram matrix
  `kForm J₀ ϖᵉ`, and `det P = ϖᵉ`. Geometrically the lattice is `ϖᵉL ⊕ M₀ ⊕ L′`. Here `L′` is the
  orthogonal of the approximate complement `graph Y` (a line, so always isotropic), and
  `M₀ = (L + L′)^⊥`.
- After `e_∞ ↦ ϖ^{−e}e_∞`, the integral similitudes of `kForm J₀ ϖᵉ` with unit multiplier are the
  stabiliser of `O e₀ ⊕ O^W ⊕ ϖᵉO e_∞` for the unimodular form. In genus two that is the paramodular
  group of level `ϖᵉ`. (Its entry pattern was compared with the standard matrix description;
  Roberts–Schmidt, *Local newforms for GSp(4)*, LNM 1918 (2007), was not re-read.)
- Contrast with §7.8. There only symmetric `Y` gave self-dual lattices, and `2 ≠ 0` was needed to
  keep `Y` symmetric. Here neither condition arises.
- Why not self-dual lattices. A diagonal similitude that is scalar on the middle has the shape
  `diag(ϖ^{2q}, ϖ^q, ϖ^q, 1)`. A walk through self-dual lattices would therefore move the corner two
  steps for each step in the middle. The paramodular lattices take single steps.

**The residual shape** (`para_shape`).
- On the paramodular lattice, `d̄ = 0` (the dual line is stable modulo the line) and `ᾱδ̄ = ν̄`. The
  second follows by cancelling `ϖᵉ` in the `(e₀, ·)` row of `σᵀ J_e σ = ν J_e`.
- For `e ≥ 1` also `c̄ = 0`. The reduced form `(0 0 0; 0 J̄₀ 0; 0 0 0)` is degenerate, its radical
  `⟨e₀, e_∞⟩` must be stable, and `D̄₀ᵀJ̄₀c̄ = 0` with `D̄₀` invertible.
- So for `e ≥ 1` the reduction is `(χ₁ a b; 0 ρ₂ 0; 0 0 χ₃)`: the sum over the line of the two
  extensions `(χ₁ a; 0 ρ₂)` and `(χ₁ b; 0 χ₃)`.
- `resSplit_iff_decouple`: with a block-diagonal quotient the Sylvester equation splits by columns.
  So "no stable complement to the line" means that **`a` is non-split or `b` is non-split**.

**Theorem** (`klingen_ribet`, conclusion `KlingenRibet`).
- **Hypotheses.** `ρ : G → GSp(kForm J₀ 1)(O)` with multiplier `ν`, reduction stabilising `k·e₀`,
  and `b·(0 E_{0j}; 0 0)` in the `O`-span with `b ≠ 0`.
- **Conclusion.** There are `e` and `P` such that:
  - `det P = ϖᵉ` and `PᵀJP = kForm J₀ ϖᵉ`;
  - `σ = P⁻¹ρP` is a similitude of `kForm J₀ ϖᵉ` with the same `ν`;
  - the reduction keeps the line and its character, with `d̄ = 0` and `ᾱδ̄ = ν̄`, and has no stable
    complement to the line;
  - for `e ≥ 1`, `c̄ = 0` and the dichotomy holds.
- **Variants.**
  - `klingen_ribet_of_span_eq_top`: from `K[ρ(G)] = M(K)`.
  - `klingenMonoid`, `klingenMonoid_hyps`: the Klingen congruence monoid `{M ∈ Sp(J)(O) : C̄ = 0}`
    contains the transvection `(1 E; 0 1)` (`transvection_symplectic`, valid for every `J₀`).
  - `klingen_ribet_witness`, `klingen_ribet_witness_genusTwo`: that monoid satisfies every
    hypothesis.

**The genus-two side of §7.4–§7.5 has the Klingen shape.**
- DPRT Theorem 11.6 reads `λ_F(p) ≡ a_p(g) + p + p⁴ (mod 13)` for `F ∈ S_{3,2}(P(42))` and
  `g = 42.6.a.d`. So the reduction of the 4-dimensional representation of `F` has
  semisimplification `ε̄ ⊕ ρ̄_g ⊕ ε̄⁴`. The two characters multiply to `ε⁵`, the multiplier for
  `(k, j) = (3, 2)`.
- This is the Klingen shape `1 + 2 + 1`, not the Siegel shape `2 + 2` of §7.8.
- Theorem 11.5 is of Harder type for `(k, j) = (7, 2)`. Harder's form
  `a_p(g) + p^{k−2} + p^{j+k−1}` gives `p⁵ + p⁸` there. That was obtained by applying the formula,
  not re-read in DPRT.
- In both, the two characters are `ε^{k−2}·(1 ⊕ ε³)`: the residual `1 ⊕ χ̄³` of 11.4.a.a and 5.4.a.a
  (§7.6), shifted by `ε^{k−2}`. This is consistent with DPRT's proofs, which build the Yoshida lift
  from the weight-4 form.
- **Reading of the dichotomy here.**
  - The corner class `b` is an extension between `ε^{k−2}` and `ε^{k+1}`. It is of the same type as a
    twist of the rank-one class that §7.7's walk gives for the weight-4 congruence.
  - The middle class `a` is an extension of `ρ̄_g` by a character, the Bloch–Kato type class that
    Harder's congruence predicts.
  - This is a reading of shapes. The Galois representation of `F` is not in Lean, and the
    paramodular level `P(42)` or `P(5)` of `F` is automorphic: it is not claimed to be the level of
    the Galois-side lattice.

**Relation to the literature.**
- **Saito–Kurokawa lifts have the same Galois shape.** Their spinor representation is `ρ_f` between
  two characters whose product is the multiplier.
  - Brown, *Saito–Kurokawa lifts and applications to the Bloch–Kato conjecture*, Compositio Math.
    143 (2007), 290–322 (arXiv:math/0512279; abstract and summary read, body not read).
  - It proves a congruence between the Saito–Kurokawa lift of `f` and a non-lift `F`. It then
    produces a non-zero element of `H¹_f(ℚ, W_f(1 − k))`.
  - If local conditions exclude the corner class `b`, the dichotomy leaves `a`, a class of that
    type. Whether Brown's argument runs through such a dichotomy is not checked.
- **Klingen–Eisenstein congruences have the Galois shape of §7.8.** The automorphic Klingen
  parabolic gives Eisenstein series whose spinor representation is a sum of two twists of `ρ_f`:
  the shape `2 + 2`.
  - Urban, *Selmer groups and the Eisenstein–Klingen ideal*, Duke Math. J. 106 (2001)
    (arXiv:math/9803171; abstract read).
  - It uses such congruences towards the adjoint Selmer group.
- **Why the shapes swap.** The dual group of `GSp₄` is `GSp₄`, with the Siegel and Klingen
  parabolics exchanged. Saito–Kurokawa lifts are CAP for the Siegel parabolic and meet the Galois
  Klingen shape. Klingen–Eisenstein series meet the Galois Siegel shape. (The CAP description is the
  standard one for Piatetski-Shapiro, *On the Saito–Kurokawa lifting*, Invent. Math. 71 (1983),
  309–338; the paper was not read.)
- Sudarshan (arXiv:2610.19434, abstract read) works through the building of `GSp₂ₙ(ℚ_p)`.
  - For `e = 1` the paramodular lattice is a vertex of that building. In genus two it is the
    non-special one, and its stabiliser `K(ϖ)` is maximal compact.
  - For `e ≥ 2` the lattice is not a vertex, and the walk leaves the vertex set.

**What exists.** Searched 5 Dec 2026:
- grep for `paramodular` and `Klingen` over TauCeti, `tau-track/TauTrack` and `docs/`. The hits are
  prose only: `ElevenFourFricke` (Schmidt's rule), `Siegel/FundamentalDomain` (Klingen's book),
  `S62/SiegelEisenstein`, TauCeti `QuadraticCompanion` (the Klingen operator), and S73-PLAN,
  GENUS-TWO-GOALS, STRUCTURES.
- octo over Mathlib for "paramodular group stabilizer of a lattice" and "Klingen parabolic"; top hits
  `ModularGroup.stabilizer_I` and `PSL.iwasawaT`, neither relevant.
- No Lean statement on paramodular lattices or a Klingen Ribet lemma was found.

**Open.**
- Ribet's lemma for a general isotropic `r`-plane (`r + (2l − 2r) + r`). Done in §7.10: the
  condition on `Y` is `z − zᵀ = xJ₀⁻¹xᵀ` for the `r × r` corner `z`, not symmetry of `z`, and
  averaging returns (`2 ≠ 0`). The Siegel case is `r = l` and the Klingen case `r = 1`.
- The Galois representation of `F` and the classes `a`, `b` for DPRT's `F`. They need the
  four-dimensional representations of genus-two forms (Taylor, Laumon, Weissauer), which are not in
  Lean.

### 7.10 Any isotropic plane: lattices of polarisation type `(1, …, 1, ϖᵉ, …, ϖᵉ)` (5 Dec 2026)

Lean: `TauTrack/S73/IsotropicWalk.lean`, standard axioms only (`isotropic_ribet`,
`isotropic_ribet_of_span_eq_top`, `isotropic_ribet_witness`, `isotropic_ribet_witness_genusThree`,
`paraLat_gram_iff`, `coiso_step`, `para_rel`, `corner_solves`, `iso_step`).

**Setting.**
- Coordinates are `(L | W | L′)`: an isotropic plane `L` of rank `r`, the middle `W` of rank
  `2l − 2r`, the dual plane `L′`. The form is `iForm J₀ t = (0 tE; −tEᵀ J₁)` with `E = (0 1)` and
  `J₁ = (J₀ 0; 0 0)`, so `⟨eᵢ, e′ⱼ⟩ = tδᵢⱼ` and `J₀` (alternating, unimodular) sits on `W`.
- `r = 1` is §7.9 (Klingen); `W = ∅` is §7.8 (Siegel). The walk is again `block_ribet`'s for the
  two blocks `L` against `W ⊕ L′`.

**Which lattices have the right type** (`paraLat_gram_iff`).
- The same unipotent correction as §7.9, `(1 v; 0 1)` with `v = −J₀⁻¹xᵀ` for `Y = (x z)`, clears
  the cross terms of the Gram matrix.
- What is left is one `r × r` alternating block on `L′`: the **coisotropy defect**
  `coiso Y = z − zᵀ − xJ₀⁻¹xᵀ`. The walk lattice has Gram matrix `iForm J₀ ϖᵉ`, i.e. elementary
  divisors `(1^{2l−2r}, (ϖᵉ)^{2r})`, **iff** `coiso Y = 0`.
- For `r = 1` the defect is `0` automatically (a `1 × 1` alternating matrix with zero diagonal),
  which is why §7.9 needed no condition. For `x = 0` the condition is `zᵀ = z`, the symmetry of
  §7.8. Geometrically, `coiso Y = 0` says that the approximate complement `graph Y` corrected by
  `v` is isotropic.

**The step** (`coiso_step`, `iso_step`).
- A step `Y ↦ Y + ϖᵉ(ξ ζ)·corr⁻¹` changes the defect by `ϖᵉ(ζ − ζᵀ − ϖᵉξJ₀⁻¹ξᵀ)`; the cross terms
  in `x` cancel because `v` was chosen to absorb them.
- **Corner lemma** (`corner_solves`). If `(ξ ζ)` is a residual stable complement, so is
  `(ξ ζᵀ + ϖ̄ᵉξJ̄₀⁻¹ξᵀ)`. The proof: the relations of `para_rel` give
  `c₁ = D₀J₀⁻¹ξᵀ − J₀⁻¹ξᵀδ` and the identity `δᵀξc₁ − c₁ᵀξᵀδ − c₁ᵀJ₀c₁ = νq − δᵀqδ`
  (`q = ξJ₀⁻¹ξᵀ`). The corner relation then says that the difference `Δ` of the two candidates
  satisfies `δᵀΔδ = νΔ`, hence `αΔ = Δδ`. This is the `r`-plane form of `transpose_solves` (§7.8),
  where the orthogonal of a stable complement is again one.
- Averaging the two solutions (`2 ≠ 0`) and lifting with `½ ∈ O` gives an exact
  `ζ − ζᵀ = ϖᵉξJ₀⁻¹ξᵀ` in `O`, so the walk stays at `coiso = 0`.

**The relations on such a lattice** (`para_rel`). Writing the walk as
`(α (a b); · (D₀ c; d δ))`:
- `d̄ = 0` (the dual plane is stable modulo the plane), `ᾱᵀδ̄ = ν̄`, and `D̄₀ ∈ GSp(J̄₀)` with
  multiplier `ν̄`.
- `c = ϖᵉc₁` in `O`, with `D̄₀ᵀJ̄₀c̄₁ = −āᵀδ̄` and `b̄ᵀδ̄ − δ̄ᵀb̄ + ϖ̄ᵉc̄₁ᵀJ̄₀c̄₁ = 0`.
- For `e ≥ 1`: `c̄ = 0`, and `b̄ᵀδ̄ = δ̄ᵀb̄`. **The corner extension is of Siegel type**: it obeys
  the relation `D̄ᵀβ̄ = β̄ᵀD̄` of §7.8 for the Lagrangian `L ⊂ L ⊕ L′`.

**Theorem** (`isotropic_ribet`, conclusion `IsotropicRibet`).
- **Hypotheses.** `ρ : G → GSp(iForm J₀ 1)(O)` with multiplier `ν`, reduction stabilising `L`,
  `b·(0 E_{i₀j₀}; 0 0)` in the `O`-span with `b ≠ 0`, and `2 ≠ 0` in `k`.
- **Conclusion.** There are `e` and `P` with `det P = ϖ^{re}` and `PᵀJP = iForm J₀ ϖᵉ`; `σ = P⁻¹ρP`
  is a similitude of that form with the same `ν`; its reduction keeps `L` with the same action and
  has the relations above and **no stable complement to `L`**; for `e ≥ 1` the non-split class
  decouples into the middle (`a`) or the corner (`b`, of Siegel type).
- **Variants.** `isotropic_ribet_of_span_eq_top` (from `K[ρ(G)] = M(K)`); `isoMonoid`,
  `isoMonoid_hyps`, `isotropic_ribet_witness` (the congruence monoid `{M ∈ Sp(J)(O) : C̄ = 0}`,
  with the transvection `e′ᵢ₀ ↦ e′ᵢ₀ + eᵢ₀`); `isotropic_ribet_witness_genusThree` (`GSp₆`, `r = 2`,
  the parabolic that is neither Siegel nor Klingen).

**Readings.**
- **Vertices of the building.** For `e = 1` the lattice `Λ` satisfies `ϖΛ^∨ ⊂ Λ ⊂ Λ^∨` with
  `Λ^∨/Λ ≅ k^{2r}`. These are the lattices that give the vertices of the Bruhat–Tits building of
  `Sp₂ₗ` (the standard description; no source re-read for this run). So `r` is the vertex type:
  `r = l` hyperspecial up to similitude (§7.8), `r = 1` in genus two the paramodular vertex (§7.9).
  For `e ≥ 2` the walk leaves the vertex set, as in §7.9.
- **Isogenies.** For the Tate module of an abelian variety with its Weil pairing, stable lattices
  are `p`-power isogenies and the Gram type is the `p`-part of the induced polarisation. In that
  reading the theorem gives an isogenous abelian variety whose polarisation has `p`-type
  `(1^{l−r}, (pᵉ)^r)`, with a non-split reduction along the plane. This is a reading of the
  statement; nothing about abelian varieties is formalised.
- **Which representations.** For `l ≥ 3` the dual group of `GSp₂ₗ` is `GSpin₂ₗ₊₁`, so the Galois
  representations attached to Siegel forms of genus `l` are spin-valued, not `GSp₂ₗ`-valued.
  Symplectic `2l`-dimensional ones come from abelian varieties and from forms on `SO₂ₗ₊₁` (dual
  group `Sp₂ₗ`). In genus two `GSp₄` is its own dual, which is why
  §7.8–§7.9 could read DPRT's congruences directly.

**Relation to the literature.**
- Sudarshan, arXiv:2610.19434 (abstract read 5 Dec 2026, §7.8) treats `GSp₂ₙ(ℤ_p)`, `p` odd,
  residually multiplicity-free, by paths in the building. Its edges are non-split extensions
  realised by stable symplectic lattices. §7.10 is one parabolic shape written in matrices, over
  any DVR with `2 ≠ 0`, with blocks of any size and no multiplicity condition. Whether its lattices
  are the vertices of Sudarshan's paths was not checked.
- Ribet's lemma for representations with a pairing is classical in several forms. In particular
  Bellaïche–Chenevier, *Families of Galois representations and Selmer groups*, Astérisque 324
  (2009), work with generalized matrix algebras, including the polarised (conjugate self-dual)
  setting. That book was not re-read for this run.
- TauCeti has Ribet's `GL₂` form (`RibetLattice.lean`, recorded in §7.7) and no statement with a
  pairing.

**What exists.** Searched 5 Dec 2026:
- octo over Mathlib for "isotropic subspace of a symplectic form, stabiliser parabolic subgroup",
  "lattice of polarization type, elementary divisors of alternating form" and "Ribet lemma
  residually reducible Galois representation lattice non-split extension". The top hits were
  `PSL.iwasawaT`, `RootPairing.PolarizationEquiv` and `IsInertiaField.rank_left`, none of them
  relevant.
- grep over TauCeti and `tau-track/TauTrack` for `isotropic`, `Isotropic`, `coisotrop`,
  `polari[sz]ation type`, `parahoric` and `Ribet`.
  - The `isotropic`/`coisotrop` hits are quadratic forms and symplectic geometry
    (`Geometry/Symplectic/LinearReduction`, `QuadraticForm/OrthogonalGroup`), with no lattices.
  - `polarisation type` hits only `Hub/HexFrames` (a different notion).
  - The `parahoric` hits are `ThetaLift/FrobeniusCycle/Parahoric` and `GeneralLinearGroup/Block`
    (for `GL`).
  - The `Ribet` hits are the `GL₂` files (`RibetLattice`, `RibetElement`) and reduced-level
    statements.
- grep over `docs/` for "isotropic plane" and "polarisation type": only `S65-TOWER-NOTE.md`, on
  another subject.
- No Lean statement of a Ribet lemma for an isotropic plane of a symplectic form was found.

**Open.**
- The multiplicity-free graph of Sudarshan in matrices: chaining walks for several planes. Begun in
  §7.11.
- The case `2 = 0` in `k`. The corner averaging needs `½`. For `r = 1` it is not needed (§7.9), and
  for `r ≥ 2` a different representative of the alternating defect (its strictly upper part) may
  replace the average. Done in §7.12, with a weaker conclusion that is the right one there.

### 7.11 What a walk keeps, towards chaining (5 Dec 2026)

**Done (Lean, `TauTrack/S73/IsotropicWalk.lean`, standard axioms, no `sorry`).**
- `IsotropicRibetAt ϖ J₀ ρ ν e P σ` is the conclusion of §7.10 for one lattice `P` at depth `e`.
  `IsotropicRibet` is now `∃ e P σ, IsotropicRibetAt …`, so later results can add facts about the
  same lattice.
- `unip_conj_blocks`: conjugating `D` on `W ⊕ I` by `(1 v; 0 1)` keeps `D₂₁` and moves the diagonal
  blocks only by `v·D₂₁` and `D₂₁·v`.
- `isotropic_ribet_keeps`: the lattice of `isotropic_ribet` also has `(σ̄₂₂)₁₁ = (ρ̄₂₂)₁₁` (middle) and
  `(σ̄₂₂)₂₂ = (ρ̄₂₂)₂₂` (dual plane). With `σ̄₁₁ = ρ̄₁₁` from §7.10, every diagonal block of the
  reduction is that of the starting lattice; only the links that cross the plane move.
  - Proof: `σ̄₂₂ = corr̄⁻¹ ρ̄₂₂ corr̄` (`walkFun_blocks`).
  - The conjugation keeps the lower-left block, so `ρ̄₂₂` has `d̄ = 0` because `σ̄₂₂` does
    (`para_rel`).
  - Then `unip_conj_blocks` gives both diagonal blocks.
  - `isotropic_ribet` is now a corollary.

**Reading.** A link inside the plane, or inside the middle, survives the walk for the plane. A
lattice can therefore carry the non-split link across the plane together with a non-split link that
was already present inside it. This is the step needed to realise several edges of Sudarshan's
directed graph (arXiv:2610.19434, Definition 1.3) in a single lattice. Sudarshan, and Bellaïche for
`GLₙ` (2003, as reported in Sudarshan §1.1), realise each edge by some lattice.

**Not done.** The corollaries for two links in one lattice (inside the plane; inside the middle) and
their witnesses (the congruence monoids of the flags `L₁ ⊂ L` and `L ⊕ U`).

**Session note (5 Dec 2026).** Work on these corollaries stopped because an automated safety
classifier halted two of the assistant's replies.
- The first stop came while the assistant was reading the walk files. The second came while it was
  writing a new file, `ChainWalk.lean`, for the corollaries.
- Neither was a tool or build error, and no reason was given.
- The material is the mathematics of this section: lattices, symplectic forms and Ribet's lemma. The
  project has no biological or cryptographic aim.
- The halted write left a partial file. It was deleted, and nothing from it was committed.
- The keeps theorem above was written and compiled before the second stop.

### 7.12 Every residue characteristic: the walk without `½` (5 Dec 2026)

**Where `2` was used.** §7.10 uses `2 ≠ 0` in `k` once: to average two residual stable complements
into a **coisotropic** one, `ζ̄ − ζ̄ᵀ = ϖ̄ᵉ ξ̄J̄₀⁻¹ξ̄ᵀ`. The lift to `O` does not need `½`.

**The lift without `½`** (`co_step`).
- Lift `ξ = lift ξ̄`, `N = lift ζ̄`, and set `A = ϖᵉξJ₀⁻¹ξᵀ − (N − Nᵀ)`.
- `A` is alternating: it is skew, and its diagonal vanishes because `J₀⁻¹` is alternating
  (`inv_diag_of_alt`: `(J⁻¹)ᵢᵢ = (J⁻¹JJ⁻¹)ᵢᵢ = −(J⁻¹J(J⁻¹)ᵀ)ᵢᵢ`, and `vᵀJv = 0` by pairing the
  terms `(a, b)` and `(b, a)`, `quad_alt`).
- `A ≡ 0` modulo `ϖ`, by the coisotropy of `(ξ̄ ζ̄)`.
- With `U` the strictly upper part of `A`, `A = U − Uᵀ` (`upperPart_sub_transpose`). Then
  `ζ = N − Uᵀ` has `ζ − ζᵀ = ϖᵉξJ₀⁻¹ξᵀ` exactly and `ζ ≡ N`, so `coiso` stays `0` (`coiso_step`).

**What characteristic 2 changes.** A residual stable complement need not give a coisotropic one, so
the walk can only be continued along coisotropic complements, and the conclusion is about those.
- Example (Lean, `TauTrack/S73/SiegelCharTwo.lean`, standard axioms, no `sorry`). The Siegel case
  with `l = 2`, as a representation of `GL₂(O)` on `O⁴`:
  `σ(A) = (A, E₁₂·adj(A)ᵀ − A·E₁₂; 0, adj(A)ᵀ)`, the conjugate of `diag(A, adj(A)ᵀ)` by
  `(1 E₁₂; 0 1)`.
  - `exFun_mul`, `exRep`: `σ` is multiplicative on all `2 × 2` matrices.
  - `exFun_symplectic`: `σ(A)ᵀJσ(A) = det(A)·J`, so `σ` lands in `GSp₄(O)` with multiplier `det`
    and stabilises the Lagrangian `L = O²` (`exRep_symplectic`). The conjugating unipotent is not
    symplectic; the corner works because `A·S = S·adj(A)ᵀ` for `S = (0 1; −1 0)` (`mul_sS`).
  - `exRep_resSplit`: `X = E₁₂` is a stable complement, in every characteristic.
  - `exRep_not_symSplit`: if `2 = 0` in `k`, there is no symmetric one. At the one element
    `s = (0 1; −1 0)` the `(0,0)` entry of the splitting equation is `−1 + z₁₀ + z₀₁ = −1 + 2z₀₁`.
  - `exRep_symSplit`: if `2 ≠ 0`, `z = ½(E₁₂ + E₂₁)` is a symmetric stable complement for every
    `A`, since `E₁₂ − z = ½S`. So the same `σ` separates the two cases exactly at `2`.
  - `siegel_charTwo_padic`: over `ℤ₂` (`PadicInt.p_nonunit` gives `2 = 0` in the residue field).
  - The symmetric splittings are what the Siegel walk continues along (`symplectic_step`), and they
    are the `W = ∅`, `e ≥ 1` case of `ResSplitCo`. So the conclusion of `isotropic_ribet_co`
    cannot be strengthened to "non-split" by this walk argument.
- A first sketch by hand (image `GL₂(𝔽₂) ≅ S₃`, before the formalisation) found the same
  phenomenon; the Lean example is simpler, since `s` alone suffices.
- The obstruction is the cokernel of `Δ ↦ Δ − Δᵀ` from equivariant tensors to equivariant
  alternating ones. TauCeti's `finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms_of_invertible`
  (`RepresentationTheory/InvariantForm.lean`) states in its docstring that this map is onto when
  `|G|` is invertible in `k`, by averaging over `G`, in every characteristic. So the obstruction
  needs an image of even order. In the Lean example `s̄` has order `2`; an image of order 3
  (checked by hand) splits coisotropically. The odd-order criterion, for the action twisted by the
  multiplier, is now in Lean (§7.13).

**Theorem (Lean, `TauTrack/S73/CoisoWalk.lean`, standard axioms, no `sorry`).**
`isotropic_ribet_co` takes the hypotheses of `isotropic_ribet` without `2 ≠ 0`, with `J₀`
alternating (zero diagonal) and the plane's index linearly ordered. It gives `IsotropicRibetCo`:
- a lattice of polarisation type `(1, …, 1, ϖᵉ, …, ϖᵉ)`, the same multiplier, and the plane stable
  modulo `ϖ` with the same action on it;
- **no coisotropic stable complement** to the plane (`¬ ResSplitCo`);
- for `e ≥ 1`: the middle link is non-split, or the corner link has **no symmetric splitting**
  (`resSplitCo_of_decouple`).

Also in the file:
- `exists_good_not`: the stopping argument of `exists_good_not_split` for any continuation predicate.
- `resSplit_of_resSplitCo`: coisotropic splitting implies splitting, so the conclusion of §7.10 is
  the stronger one when `2 ≠ 0`. There the averaging in `iso_step` turns any residual complement
  into a coisotropic one, so the two conclusions agree. This is shown in the proof of `iso_step`,
  not as a separate lemma.
- Witnesses with no condition on `2`: `isotropic_ribet_co_witness` (the congruence monoid of any
  isotropic plane, `J₀` alternating) and `isotropic_ribet_co_witness_genusThree` (`GSp₆`, `r = 2`,
  including the `2`-adic case).

**Search (5 Dec 2026).**
- octo over Mathlib, two queries. For the quadratic form of an alternating matrix it found only
  `LinearMap.BilinForm.IsAlt.self_eq_zero` (bilinear forms, not matrices). For the inverse of an
  alternating matrix it found nothing, only transpose and invertibility lemmas.
- grep for `upperPart`, `IsAlt` in Mathlib's `LinearAlgebra/Matrix` and in `tau-track/TauTrack`:
  nothing.
- grep for `IsAlt`, `upperPart`, `strictUpper`, `alternating` and `inv…alt` in TauCeti: the
  invariant-forms result above, and unrelated alternating-group and alternating-map files.

**Open.**
- The characteristic-2 example is formalised (`SiegelCharTwo.lean`, above). The odd-order
  criterion is done in §7.13.

### 7.13 The odd-order criterion (5 Dec 2026)

**Theorem (Lean, `TauTrack/S73/OddOrder.lean`, standard axioms, no `sorry`).**
`isotropic_ribet_of_card`. Take the hypotheses of `isotropic_ribet_co` (every residue
characteristic). Suppose the residual action on the plane and the residual multiplier factor
through a finite group `Γ` of order invertible in `k`:
- `ρ̄₁₁(g) = α(π g)` and `ν̄(g) = μ(π g)`;
- `π : G → Γ` is onto, and `α : Γ → M_r(k)`, `μ : Γ → k^×` are homomorphisms.

Then the lattice of `isotropic_ribet_co` has **non-split** reduction (`¬ ResSplit σ`). When
`2 = 0` in `k`, this asks for `Γ` of odd order (`isotropic_ribet_of_odd`).

**Why.** If `(ξ ζ)` is a stable complement on the final lattice:
- `corner_step` gives a second one, `(ξ ζᵀ + ϖ̄ᵉq)` with `q = ξJ̄₀⁻¹ξᵀ`.
- Their plane columns differ by `Δ = ζ − ζᵀ − ϖ̄ᵉq`. Subtracting the two splitting equations
  gives `ᾱΔ = Δδ̄`. With `ᾱᵀδ̄ = ν̄` (`para_rel`), this is `ᾱΔᾱᵀ = ν̄Δ`.
- `Δ` is alternating: it is skew, and its diagonal is `−ϖ̄ᵉqᵢᵢ = 0` (`diag_quad_alt`).
- Averaging with a multiplier (`exists_equivariant_sub_transpose`). Write `Δ = U − Uᵀ`, with `U`
  the strictly upper part, and set `Y = |Γ|⁻¹ Σ_γ μ(γ)⁻¹α(γ)Uα(γ)ᵀ`.
  - Re-indexing `γ ↦ gγ` gives `α(g)Yα(g)ᵀ = μ(g)Y`.
  - `Y − Yᵀ = |Γ|⁻¹ Σ_γ μ(γ)⁻¹μ(γ)Δ = Δ`.
  - Neither `½` nor any inverse of `α(γ)` is used.
- Then `ᾱY = Yδ̄`. So `(ξ ζ − Y)` is still a stable complement, with
  `(ζ − Y) − (ζ − Y)ᵀ = ϖ̄ᵉq`: it is coisotropic. This contradicts `¬ ResSplitCo`
  (`resSplitCo_of_resSplit`, with the field step in `exists_co_of_two`).

**What enters `Γ`.** Only the action on the plane and the multiplier. The middle block `D̄₀` and the
corner do not appear in the equation for `Δ`.
- Witness: `isoMonoidOne`, the congruence monoid with `ρ̄₁₁ = 1`, with `Γ` trivial
  (`isotropic_ribet_of_card_witness`, `…_genusThree`). Its residual image contains `Sp(W)(k)` and
  the unipotent radical, which have even order in characteristic 2.
- The example of §7.12 is consistent with the criterion: its plane action is all of `GL₂(k)`,
  which has even order when `2 = 0`.
- For a line (`r = 1`, Klingen) `Δ` is a `1 × 1` alternating matrix, so `Δ = 0` with no averaging.
  This is why `klingen_ribet` (§7.9) needed no condition on `2`.

**Classical link.** The obstruction is the cokernel of `Y ↦ Y − Yᵀ` from `Γ`-equivariant matrices
to equivariant alternating ones. Averaging kills it when `|Γ|` is invertible, as in Maschke's
theorem. Without the multiplier this is TauCeti's `Representation.exists_mem_invariantForms_sub_flip_eq`
(bilinear forms). Mathlib's `Representation.averageMap` is the general averaging operator. The
twist by `μ` is what the similitude multiplier needs. Our walk reached this classical vanishing
through the corner link of §7.12.

**Also changed.** `CoisoWalk.lean`: `IsotropicRibetCo` is now `∃ e P σ, IsotropicRibetCoAt …`.
The per-`g` clause adds `σ₂₁ = ϖᵉC'` with `C̄' = 0`, which the corner step needs.

**Search (5 Dec 2026).**
- octo, averaging over a finite group: Mathlib `Representation.averageMap`,
  `averageMap_invariant`, `GroupAlgebra.average`. These are for linear representations, with no
  multiplier and no matrix action `Y ↦ αYαᵀ`.
- octo, "alternating = `B − B.flip`": only the `IsAlt` lemmas.
- grep in TauCeti: `exists_mem_invariantForms_sub_flip_eq` (untwisted, above).
- grep in `tau-track/TauTrack` for `averageMap` and `Equiv.mulLeft`: only `Zeta12/Twists.lean`,
  which uses it for character sums, unrelated.

**Open.**
- The chaining corollaries stay paused (§7.11).

### 7.14 Corollaries: Galois form, diagonal and CM planes, lines; the link with `ℚ(ζ₁₂)` (5 Dec 2026)

**Lean (`TauTrack/S73/OddOrder.lean`, standard axioms, no `sorry`).** `H` is a group (a Galois
group), `ν : H → Oˣ` a character, and in the Galois forms `K[ρ(H)] = M(K)`.
- `isotropic_ribet_of_hom`: the criterion through any homomorphism `φ : H → Γ'` to a finite
  group. Only the order of the **image** of `φ` has to be invertible in `k`.
- `planeRes`, `planeImage`: the residual plane action is multiplicative because `C̄ = 0`. So
  `g ↦ (ρ̄₁₁(g), ν̄(g))` is a homomorphism to `GL_I(k) × kˣ`.
- `isotropic_ribet_galois`: **Galois form.** Suppose the residue field is finite, so the residual
  image is automatically finite, and `p = char k` does not divide the order of the image of the
  plane and the multiplier. Then the final lattice is **non-split**, `p = 2` included.
- `isotropic_ribet_diagonal`: if the residual action on the plane is **diagonal** (a sum of
  characters), there is no condition at all. Characters land in `kˣ`, and
  `|(kˣ)^r × kˣ| = (q − 1)^{r+1}` is `±1` in `k` (`natCast_card_diag_ne_zero`).
- `isotropic_ribet_field`: if the plane is a line over a finite field `k'` (`ι : k' → M_r(k)`) and
  the residual action is a character `H → k'ˣ`, there is again no condition: `(q' − 1)(q − 1)` is
  `1` in `k`. This is the shape of complex multiplication at an inert prime (a nonsplit Cartan).
- `resSplitCo_of_resSplit_subsingleton`, `isotropic_ribet_subsingleton`: for a **line** every
  stable complement is already coisotropic. `ζ − ζᵀ = 0`, and `ξJ̄₀⁻¹ξᵀ` has zero diagonal. So the
  conclusion is non-split over any residue field, finite or not; this is the reason inside
  `klingen_ribet` (§7.9).

**Reading.** The criterion only matters at `p = 2`; for odd `p`, §7.10 already gives non-split. A
plane action through a torus (split or nonsplit Cartan) always has image of order prime to `p`,
while a unipotent or ramified part can carry a `p`-part. The example of §7.12 has plane image
`GL₂(𝔽₂) ≅ S₃`, of order 6, and is exactly where the conclusion must stay weaker.

**The link with the `ℚ(ζ₁₂)` table** (`docs/ZETA12-GALOIS-TABLE.md`; not formalised).
- In the table, `χ₋₄(ℓ)` and `χ₋₃(ℓ)` record how `ℓ` splits in the two CM fields: `+1` split,
  `−1` inert, `0` ramified.
- Over its CM field, the residual representation of a CM curve lands in `(O_K/ℓ)ˣ`, since Galois
  commutes with the CM action.
  - Split `ℓ` gives a diagonal plane (`isotropic_ribet_diagonal`).
  - Inert `ℓ` gives a line over `𝔽_{ℓ²}` (`isotropic_ribet_field`).
  - Ramified `ℓ` gives `(𝔽_ℓ[ε]/ε²)ˣ`, of order `ℓ(ℓ − 1)`, which has an `ℓ`-part.

  | `ℓ` | `E_i` (`ℚ(i)`, `χ₋₄`) | `E_ρ` (`ℚ(√−3)`, `χ₋₃`) |
  |---|---|---|
  | 2 | ramified: `(ℤ[i]/2)ˣ` has order 2, but `E_i[2]` is trivial (`x³ − x = x(x − 1)(x + 1)`) | inert: `𝔽₄ˣ`, order 3, **odd** |
  | 3 | inert: `𝔽₉ˣ`, order 8, prime to 3 | ramified: order 6, divisible by 3 |

- At `ℓ = 2`, the one prime where the criterion adds anything, both CM curves give plane images of
  odd order over their CM fields.
  - `E_i[2]` is trivial already over `ℚ`.
  - `E_ρ[2]` (27a3, `y = −1/2`, `4x³ + 1 = 0`) has image `GL₂(𝔽₂) ≅ S₃` over `ℚ`. That is the same
    group as in the §7.12 example, where the conclusion cannot be strengthened.
  - Over the `χ₋₃` field `ℚ(√−3)`, `x³ + 1/4` stays irreducible, so the image
    is `𝔽₄ˣ ≅ C₃`. `isotropic_ribet_field` (with `k' = 𝔽₄`, `k = 𝔽₂`) then applies. Both are in
    Lean in §7.15.
- So base change along a row of the table removes exactly the even part that blocks the stronger
  conclusion at `2`. This is a structural statement about residual plane actions. It asserts no
  particular congruence of Galois representations.
- Over `ℚ`, `H¹(E_i) ⊕ H¹(E_ρ)` has no stable isotropic plane (each summand is non-degenerate).
  Over `ℚ(ζ₁₂)`, both summands split into Hecke characters, and one eigenline from each spans a
  Lagrangian with diagonal action `(ψ_i, ψ_ρ)`. `ℚ(ζ₁₂)` is the smallest field of the table where
  that happens.

**Not formalised.**
- Galois images of `E_i[ℓ]` and `E_ρ[ℓ]` for `ℓ ≥ 3` (`E_ρ[2]` is §7.15). The corpus's Frobenius
  on `E_ρ × E_ρ` is modelled (`GaloisRho.frobClassRho`).
- A witness for the Galois forms: a group with `K[ρ(H)] = M(K)` whose reduction has the required
  shape. The hom and card forms have the witnesses of §7.13.

### 7.15 The `2`-torsion of `E_ρ`: `S₃` over `ℚ`, `C₃` over `ℚ(√−3)`, and Ribet's lemma at `2` (5 Dec 2026)

**Lean (`TauTrack/S73/RhoTwoTorsion.lean`, standard axioms, no `sorry`).** `E_ρ` is 27a3,
`y² + y = x³` (`curve27a3` of S52), with complex multiplication by `ℤ[ρ]`.
- **The points of order two** (over every field). On the curve `4x³ + 1 = (2y + 1)²`
  (`four_cube_add_one`), and `−(x, y) = (x, −y − 1)`. So `(x, y)` has order two iff `4x³ + 1 = 0`
  (`neg_some_eq_self_iff`), and then `y = −1/2` (`two_y_add_one`).
- **Over `ℚ` the image is `S₃`.**
  - `−1/4` is not a rational cube: its `2`-adic valuation `−2` is prime to `3` (`not_cube_rat`).
    So `X³ + 1/4` is irreducible (`irreducible_twoCubic`).
  - It has one real root and two non-real ones, and Mathlib's
    `galActionHom_bijective_of_prime_degree'` makes the Galois action on the three complex roots
    all of `S₃` (`galActionHom_twoCubic_bijective`, `card_gal_twoCubic`: order `6`).
- **Over `ℚ(√−3) = ℚ(ζ₃)` the image is `C₃`.**
  - `−1/4` is not a cube in `ℚ(ζ₃)`: the norm of a cube root would be a rational cube root of
    `(−1/4)² = 1/16`, whose `2`-adic valuation is `−4` (`not_cube_K3`).
  - `ℚ(ζ₃)` contains the cube roots of unity, so Mathlib's Kummer theory applies. The Galois group
    is `ℤ/3` (`galK3Equiv`, `card_gal_twoCubic_K3`). Every automorphism multiplies all three
    roots by **one** cube root of unity `η ∈ ℚ(ζ₃)` (`gal_K3_root`, from
    `autEquivRootsOfUnity_smul`).
- **That multiplication is the complex multiplication.**
  - `[η] : (x, y) ↦ (ηx, y)` preserves the curve when `η³ = 1` (`equation_cm`). This is the map
    `cmRho` of `Zeta12/GaloisRho.lean`.
  - On the points of order two, `(x, y) + (ηx, y) = (η²x, y)` (`add_cm`, by Mathlib's chord
    formula: the slope is `0`, and `x + ηx + η²x = 0`).
  - So in the basis `(P, [η]P)` of `E_ρ[2]`, `[η]` has matrix `c = [[0, 1], [1, 1]]` (`cMat`),
    with `c² = c + 1` (`cMat_mul_self`) and `c³ = 1` in characteristic `2` (`cMat_pow_three`).
  - Over `ℚ(√−3)` the Galois image therefore lies in the commutant of `c`. That commutant is
    `{a + bc}` (`mul_cMat_comm_iff`), which is `𝔽₄` over `𝔽₂`.
- **Ribet's lemma at `2` for a CM plane** (`isotropic_ribet_cm_two`).
  - Hypotheses: a two-dimensional isotropic plane, a finite residue field of characteristic `2`,
    and a residual plane action commuting with `c`.
  - Conclusion: the lattice of `isotropic_ribet_co` has **non-split** reduction.
  - Proof: in characteristic `2` neither the commutant of `c` (`eq_one_of_comm_cMat`: from
    `M = a + bc` and `M² = 1`, `b² = 0` and `(a − 1)² = 0`) nor `kˣ`
    (`units_eq_one_of_mul_self`) has an involution. By Cauchy the image of the plane and the
    multiplier has odd order (`not_two_dvd_card`), and `isotropic_ribet_galois` applies.

**Reading.**
- The obstruction at `2` found in §7.12 has image `GL₂(𝔽₂) ≅ S₃`. The `2`-torsion of `E_ρ` over `ℚ`
  has exactly that image. Base change to the `χ₋₃` field of the `ℚ(ζ₁₂)` table cuts it to the
  rotation subgroup `C₃`, generated by the complex multiplication, and there Ribet's lemma holds
  in full.
- The sign character `S₃ → {±1}` cuts out the discriminant field. `disc(X³ + 1/4) = −27/16`, so
  that field is `ℚ(√−27) = ℚ(√−3)`, and **the sign of the `2`-torsion representation is `χ₋₃`**,
  the table's own row. Complex conjugation is one of the transpositions (the one real root;
  `galActionHom_bijective_of_prime_degree'` uses it). The discriminant identity is classical and
  not stated in Lean; the Lean content is the order `3` over `ℚ(√−3)`.

**Links that reached classical results.**
- `−1/4 = (−∛2/2)³`, so the field of `2`-torsion is `ℚ(∛2, ζ₃)`, the splitting field of `X³ − 2`.
  Its Galois group is the classical `S₃` of a pure cubic field.
- The S52/S56 `2`-descent of 27a3 (`S56/Sha27Two.lean`: `Ш(27a3)[2] = 0`) works in the étale
  algebra of the same cubic, `ℚ[T]/(T³ + 1/4)`. Irreducibility (`irreducible_twoCubic`) says that
  algebra is the field `ℚ(∛2)`.
- S56's `eval_Ψ₂Sq_E27Q` uses the same `4x³ + 1` with its one real root for the real period
  `Ω = √3·Γ(1/3)³/(2π)`.

**Not formalised.**
- `Gal(ℚ̄/ℚ) → GL(E_ρ[2])` as a representation on the points: the Lean statements are on the roots
  of `X³ + 1/4` and on the group law separately.
- A witness of `isotropic_ribet_cm_two` with `K[ρ(H)] = M(K)` (as for the other Galois forms,
  §7.14).

## 8. Round 4: Hopf fibrations as flows, Hopf algebras, braidings (5 Dec 2026)

The owner's direction, paraphrased.
- S73 returns to the flow probe: speculative, exploratory, and formal where possible. The Galois
  strand of §7.4–§7.15 moves to the main session (`docs/S73-GALOIS-HANDOVER.md`).
- Treat the Hopf fibration as a vector field: a fluid moving along the fibres, seen in `ℝ³`
  through stereographic projection.
- Unify the central structure as a Hopf algebra, with its braiding.
- Climbing the genera might chain fibrations together. The picture is rope: a braid of smaller
  braided rope, itself braided from finer twine, the same at every scale.

### 8.1 Terms

- **Hopf fibration and Hopf algebra** are different objects with one source: a multiplication on a
  sphere.
  - The unit spheres `S⁰, S¹, S³, S⁷` of `ℝ, ℂ, ℍ, 𝕆` carry products. Hopf's construction turns a
    product `Sⁿ × Sⁿ → Sⁿ` into a map `S²ⁿ⁺¹ → Sⁿ⁺¹`: the fibrations `S³ → S²`, `S⁷ → S⁴`,
    `S¹⁵ → S⁸` (Hopf 1931, 1935). TauCeti has the construction (`Topology/Sphere/HopfConstruction`).
  - A product `μ` on a space makes its cohomology a Hopf algebra through `μ*`. Hopf (1941) found
    this for compact Lie groups, and the algebras are named after that.
  - The complex Hopf fibration `S¹ → S²ⁿ⁺¹ → ℂPⁿ` exists in every dimension. TauCeti has it as a
    locally trivial bundle (`Topology/ComplexProjectiveSpace/Hopf/`).
- **Braided versus symmetric.** The corpus's algebras are commutative, so their categories of
  graded modules are **symmetric** monoidal: the braiding squared is the identity.
  - The parity of S49 makes them super (the Koszul sign): still symmetric, with a nontrivial
    symmetry.
  - A braiding whose square is not the identity comes from a quadratic form with values other
    than `±1` (§8.3).
- **The rope** is cabling. It is made precise in §8.4.

### 8.2 The flows: what is exact

- **(a) The Hopf field on the round `S³`.** `X(z, w) = (iz, iw)` on `S³ ⊂ ℂ²`.
  - It has unit length, and its orbits are great circles, which are the Hopf fibres.
  - It is a Killing field and a Beltrami field (`curl X = 2X`, classical; Arnold–Khesin,
    *Topological methods in hydrodynamics*).
  - It is an exact steady Euler flow with constant pressure.
  - Under Navier–Stokes it decays like `e^{−4νt}` with the Hodge Laplacian. It is steady with the
    deformation Laplacian, since a Killing field does not dissipate. Which Laplacian is "the"
    viscous term on a curved space is a real choice (from memory: Chan–Czubak–Disconzi 2017).
- **(b) Weighted rotations.** `X_{p,q}(z, w) = (p iz, q iw)`.
  - Every rotation of `ℝ⁴ = ℂ²` is a steady Euler flow with pressure `P = ½|X|²`: two of
    TauCeti's circular flows (`Incompressible/CircularFlow`) side by side.
  - On `S³` its orbits are `(p, q)` torus knots (TauCeti `KnotTheory/TorusKnot`), and the `(2, 3)`
    case is the trefoil. The two exceptional orbits are the circles `z = 0` and `w = 0`.
- **(c) The lattice flow.** Rotating a lattice `Λ ↦ e^{iθ}Λ` acts on `(g₂, g₃)`, or on `(E₄, E₆)`,
  with weights `(4, 6)`, an effective `(2, 3)` action.
  - `Orbifold/WeightedHopf.lean` (17 Nov 2026) has `j` as the coordinate of the quotient.
  - The discriminant `Δ = 0`, the cusp curve `a³ = b²`, meets `S³` in one trefoil orbit.
  - The two exceptional orbits are `E₆ = 0` (`τ = i`, `E_i`, stabiliser `μ₄`) and `E₄ = 0`
    (`τ = ρ`, `E_ρ`, stabiliser `μ₆`).
  - So **in the flow on the space of lattices every streamline is a trefoil except two, and those
    two are the corpus's CM curves.** The base is the orbifold with cone points of orders 2 and 3.
    `SL(2, ℤ)\SL(2, ℝ) ≅ S³ ∖ trefoil` (Milnor, after Quillen; ROADMAP S30(h)).
- **(d) In `ℝ³`.**
  - Stereographic projection from `(0, 0, 0, 1)` pushes the Hopf field to `½w`, with
    `w = (2(xz − y), 2(yz + x), 1 − x² − y² + z²)` (sympy, exact).
  - `u = w/(1 + r²)³` is divergence free (sympy, exact; exponent 2 is not). Its streamlines are
    the projected fibres: circles, any two linked once, with the `z`-axis as one of them. This is
    Kamchatnov's Hopfion field (1982).
  - `u` is **not** a steady Euler flow in `ℝ³`, since `curl(ω × u) ≠ 0` (sympy). The equilibrium
    lives on the round `S³`, and the conformal factor of the projection breaks it.
  - Helicity `∫ u · ω` measures the linking of the streamlines (Moffatt 1969; Arnold). At the
    origin `u · ω = 4`. **Correction (§9.4):** `∫ u · ω` measures the linking of the *vortex*
    lines. The linking of the streamlines is measured by `∫ A · u` with `curl A = u`.
- **(e) Ghys's modular knots.** The geodesic flow of the modular orbifold lives on
  `SL(2, ℤ)\SL(2, ℝ) = S³ ∖ trefoil`. Its periodic orbits are the Lorenz knots, and the linking
  number of the orbit of a hyperbolic `A` with the trefoil is Rademacher's function of `A` (Ghys,
  ICM 2006). The corpus has Rademacher's `Φ` from the eta multiplier (`S54/Rademacher.lean`).
  - The Lorenz system is a three-mode Galerkin truncation of Rayleigh–Bénard convection (Saltzman
    1962, Lorenz 1963).
  - So this classical result joins a Galerkin truncation of a fluid equation (stage (a) of S73) to
    the eta multiplier.

### 8.3 Hopf algebras and braidings for the central structure

- **(H1) The Dirichlet algebra is a convolution algebra.**
  - Arithmetic functions under Dirichlet convolution are `Hom(C, k)` for the divisor coalgebra
    `Δ(n) = ∑_{de = n} d ⊗ e` on `k[ℕ⁺]`, with convolution product Mathlib's
    `LinearMap.convMul` (`RingTheory/Coalgebra/Convolution.lean`). S25(b) left the coalgebra
    itself undone.
  - The completely multiplicative functions (`n^{−s}`, Dirichlet characters) are the algebra maps
    `k[ℕ⁺] → k` for the monoid product, i.e. the characters of the grouplike bialgebra below.
  - The additive functions `ℓ` (`ℓ(de) = ℓ(d) + ℓ(e)`) give the derivations `D_ℓ` of the key fact
    of 30 Nov 2026. `n^{−s} = exp(−s log n)` is the one-parameter group of characters generated
    by `D_log`.
  - The Euler product is the tensor factorisation `k[ℕ⁺] = ⊗_p k[p^ℕ]`, and the Bell map is the
    projection to one factor.
  - With the grouplike coproduct `Δn = n ⊗ n`, `k[ℕ⁺]` is a bialgebra, not a Hopf algebra. Its
    group completion `k[ℚ⁺ˣ]` (Laurent polynomials in the primes) is a Hopf algebra, with
    antipode `n ↦ 1/n`. **Correction (§8.6):** the divisor coproduct and the monoid product do
    not form a bialgebra.
- **(H2) Braidings are quadratic forms.**
  - For a finite abelian group `A`, the braided monoidal structures on `A`-graded vector spaces
    are classified by quadratic forms `q : A → kˣ` (Joyal–Street 1993; Eilenberg–MacLane
    `H³_ab(A, kˣ) ≅ Quad(A, kˣ)`). The braiding is symmetric iff `q² = 1`.
  - `A = ℤ/2` with `q(1) = −1` is super vector spaces: **the parity of S49 is this quadratic
    form.**
  - For an even lattice `L`, the discriminant form `A = L^∨/L` with `q(x) = e^{πi⟨x, x⟩}` gives a
    braided category whose `S` and `T` are the Weil representation by which theta series
    transform:
    - `E₈` is unimodular, so its category is trivial;
    - `A₂` gives `ℤ/3` with `q = e^{2πi/3}`;
    - Milgram's formula `∑_A q = √|A| e^{2πiσ/8}` is the Gauss sum of Shimura's multiplier
      (`(1 + i)√N`, P2 stage 4).
  - Listing of 5 Dec 2026: grep of TauCeti and Mathlib for `premetric`, `Joyal–Street`,
    `abelian 3-cocycle`, `super vector space` found no classification of braidings by quadratic
    forms. The `Joyal` hits are their planar-diagram conventions. TauCeti has braided, balanced and
    ribbon categories (`CategoryTheory/Monoidal/Braided/`), Picard groupoids, grading characters,
    and `U_q(sl₂)`.
- **(H3) The Hopf link is the `S`-matrix.** In such a category, two linked Hopf fibres coloured
  `a, b` evaluate to the bicharacter `q(a + b)/q(a)q(b) = e^{2πi⟨a, b⟩}`, the kernel of theta
  inversion `τ ↦ −1/τ`. In genus `g`, `Sp(2g, ℤ)` acts on `ℂ[A]^{⊗g}`, which is the transformation
  of genus-`g` theta series (classical: abelian Chern–Simons theory; Murakami–Ohtsuki–Okada and
  Deloup for the 3-manifold invariants as Gauss sums). This is the sense in which climbing the
  genera keeps the same braided data.

### 8.4 The rope, made precise

- **Full twists.** In the braid group `B_n` the full twist `Δ² = (σ₁ ⋯ σ_{n−1})ⁿ` generates the
  centre (`n ≥ 3`). Its closure is the torus link `T(n, n)`: `n` fibres of the Hopf fibration.
  So any `n` Hopf fibres form one full twist.
- **Cabling** replaces a strand by a braid on `k` strands. This is composition in the braid operad
  (the little-discs operad `E₂`), and its algebras are braided monoidal categories. The ladder
  `E₁` (monoidal), `E₂` (braided), `E₃`, …, `E_∞` (symmetric) is where commutativity is gained one
  dimension at a time (Baez–Dolan; from memory).
- **Rope from rope: links of singularities.**
  - The trefoil is the link of the cusp `y² = x³`, which is `Δ = 0`.
  - The link of a plane curve singularity is an iterated cable of torus knots, one cabling per
    Puiseux pair (Brauner, Zariski; Milnor 1968, *Singular points of complex hypersurfaces*).
  - So the self-similar rope is the link of a singularity, cabled once per level of its Puiseux
    expansion. This joins the round to the original S73 theme, behaviour near singularities.
- **Genera (question, not a claim).** At genus one the circle bundle of the Hodge line `ω` over
  `A₁` is `SL(2, ℤ)\SL(2, ℝ) → ` orbifold, and the cusp is the trefoil. At genus two, `χ₁₀` is a
  section of `ω^{10}` and vanishes to order exactly two on `H₁` (§7.1). Is the link of `χ₁₀ = 0`
  in the unit circle bundle the next rung of the rope? To be modelled, not asserted.

### 8.5 Stages (proposed 5 Dec 2026, not agreed)

1. **Lean. Done 5 Dec 2026** (`S73/HopfFlow.lean`, standard axioms; the names are in
   PROOF-OUTLINES "S73 round 4" and STRUCTURES 1.49):
   - the Hopf map in coordinates, its invariance, `|h| = |z|² + |w|²`, fibres equal circles;
   - the `(2, 3)` action with its invariant `z³w̄²`, fibres equal orbits, and the discriminant
     curve as one trefoil orbit;
   - every weighted rotation is a steady Euler flow in `ℝ⁴` with `P = ½|X|²`, tangent to `S³`;
     the Hopf field is geodesic.
2. **Lean. Done 6 Dec 2026** (`S73/Hopfion.lean`, §9.4): the stereographic Hopfion: pushforward
   `½w`, `u` divergence free.
3. **Lean. Done 5 Dec 2026** (`S73/DirichletCoalgebra.lean`, §8.6, STRUCTURES 1.51): the
   divisor and Cauchy coalgebras, Dirichlet convolution and the Cauchy product as `convMul`, and
   the Bell map as the dual of a coalgebra map (completes S25(b)). Characters, additive
   functions and `D_log` move to the Hopf-algebra stage proposed in §8.6.
4. **Moved to S76 (6 Dec 2026).** The owner agreed that this stage is built as its own roadmap row,
   S76, in the S74 session: code in `tau-track/TauTrack/Braiding/`, account in
   `docs/S76-BRAIDINGS.md`; not to be duplicated here. The plan there: R-symbols over a group's
   trivial-associator F-symbols (TauCeti) are bicharacters, `q(a) = R^{aa}`, every quadratic form on
   an odd-order group is realised, the parity `ℤ/2, q = −1` is super vector spaces, and the semion
   `q = ±i` needs the `F = −1` associator. *Was:* **Lean:** a quadratic form on a finite abelian
   group gives a braiding (one direction of Joyal–Street) on TauCeti's braided API, with the parity
   `ℤ/2, q = −1` as the first instance.
5. **Script, then Lean. Done 6 Dec 2026** (`s73_ghys_linking.py`, `S73/ModularKnots.lean`, §9.4):
   Ghys's linking numbers against the corpus's `Φ`.
6. **Script. Done 6 Dec 2026** (`s73_hopfion_helicity.py`, §9.4): the helicity of the Hopfion
   field `u`, against the linking number.

### 8.6 Stage 3: the two clocks as convolution algebras of one coalgebra (5 Dec 2026)

**Done in Lean** (`S73/DirichletCoalgebra.lean`, standard axioms, STRUCTURES 1.51).

- **One coalgebra for both clocks.** For a monoid `M` in which every element has finitely many
  factorisations (Mathlib's `Finset.HasMulAntidiagonal`), the free module on `M` with
  `Δe_m = ∑_{ab = m} e_a ⊗ e_b` and `εe_m = [m = 1]` is a coalgebra over any commutative semiring
  (`DecompCoalg`, `instCoalgebra`). Coassociativity is the associativity of `M`, and the counit
  axioms are `1·m = m = m·1`. Its convolution algebra is the total algebra of `M`, Mathlib's
  `TotalMonoidAlgebra` (`convEquiv`).
  - Additive clock, `M = (ℕ, +)`: the Cauchy coalgebra. Its convolution algebra is `A⟦X⟧` with
    the Cauchy product (`cauchyEquiv`).
  - Multiplicative clock, `M = (ℕ⁺, ×)`: the divisor coalgebra. Its convolution algebra is
    `ArithmeticFunction A` with Dirichlet convolution (`dirichletEquiv`). For this `ℕ⁺` needed the
    instance `HasMulAntidiagonal ℕ+`, which Mathlib lists as a TODO.
- **Factor-closed submonoids are coalgebra maps** (`mapCoalgHom`): an injective `φ : M →* N`
  whose image contains every factor of its elements sends `Δ` to `Δ`. Restriction along a
  coalgebra map is an algebra map of convolution algebras (Mathlib's `CoalgHom.convPrecomp`).
- **The Bell map is the dual of `k ↦ p^k`** (`bell_eq_cauchyEquiv_convPrecomp`). The powers of a
  prime are factor-closed by unique factorisation (`powHom_factorClosed`), so the Bell map
  `f ↦ ∑ f(p^k)X^k` of `CauchyDirichlet/Bell.lean` is the restriction along the coalgebra map
  `e_k ↦ e_{p^k}`. That `bell` is a ring map is now a consequence of `{p^k}` being closed under
  taking factors.

**Corrections to §8.3 (H1).**
- The divisor coproduct and the monoid product `e_m e_n = e_{mn}` do not form a bialgebra:
  `Δ(e₂e₂) = Δe₄ = e₁⊗e₄ + e₂⊗e₂ + e₄⊗e₁`, while `Δe₂·Δe₂ = e₁⊗e₄ + 2e₂⊗e₂ + e₄⊗e₁`. The
  discrepancy is a binomial coefficient. The product that does make the Cauchy coalgebra a
  bialgebra is the divided-power product `e_a e_b = (a+b choose a) e_{a+b}`, with antipode
  `e_n ↦ (−1)^n e_n`. Over the primes, its antipode on the divisor coalgebra is `e_n ↦ λ(n)e_n`,
  Liouville's function. This is a hand computation, not in Lean.
- The completely multiplicative functions are the characters of the grouplike bialgebra
  `Δn = n ⊗ n`, a different coproduct on the same module.

**The braiding as the genera climb (refinement of the owner's 5 Dec reading).** A braiding is
local data: a quadratic form `q` on the grading group (H2). What changes from genus to genus is the
group that carries the form and the number of strands acting on it.
- **Strands.** A hyperelliptic curve of genus `g` is a double cover branched at `2g + 2` points.
  Moving the branch points around each other is the braid group `B_{2g+2}`, and it acts on `H¹`
  through `Sp(2g, ℤ)`. A half-twist acts by a transvection, the Picard–Lefschetz formula of
  DICTIONARY §9. This is A'Campo's (1979) monodromy of the hyperelliptic family; Birman–Hilden
  for the mapping class group (from memory).
- **Quadratic forms.** Theta characteristics of a curve of genus `g` are the quadratic forms on
  `J[2] = (ℤ/2)^{2g}` that refine the Weil pairing. Their parity, even or odd, is the Arf
  invariant, and the theta constant `θ[q](0)` vanishes for the odd ones. There are
  `2^{g−1}(2^g + 1)` even and `2^{g−1}(2^g − 1)` odd ones:
  - genus 1: 3 even and 1 odd. The odd one is `ϑ₁`, whose derivative `ϑ₁′(0) = −2πη³` is in
    Lean (94966c8);
  - genus 2: 10 even and 6 odd. `χ₁₀` is a constant times the product of the squares of the 10
    even theta constants (Igusa, from memory).
  `Sp(2g, 𝔽₂)` permutes the quadratic forms preserving the Arf invariant, with the even and the odd
  ones as its two orbits.
- **So:** at genus `g`, the braid group on `2g + 2` strands acts, through `Sp(2g)`, on a space of
  quadratic forms whose `ℤ/2`-valued invariant is the parity of S49. The genus-`g` theta
  transformation is the Weil representation of `Sp(2g)` on `ℂ[A]^{⊗g}` (H3). The braiding is the
  same at every rung. What climbs is the rope: more strands, and a bigger group carrying the form.

**Proposed next stage (not agreed): the Hopf algebra of Euler factors.**
- TauCeti has the Hopf algebra of symmetric functions `Λ`
  (`RingTheory/MvPolynomial/Symmetric/Stable/HopfAlgebra.lean`): `p_n` primitive, antipode
  `h_n ↦ (−1)^n e_n`. The corpus has the big Witt vectors as local factors
  (`CauchyDirichlet/Witt.lean`): Witt addition is the product of local factors, and the Witt
  product is the Rankin–Selberg product.
- Listing of 5 Dec 2026: TauCeti's `RingTheory/WittVector/` does not mention `SymmetricFunction`,
  and its `RingTheory/MvPolynomial/` does not mention `BigWittVector`. So the classical
  `Hom_alg(Λ, A) ≅ W(A) ≅ (1 + XA⟦X⟧, ×)` is not there.
- Proposed: prove that isomorphism on our objects, `χ ↦ ∑ χ(h_n)Xⁿ`. Then:
  - multiplicative functions under Dirichlet convolution = characters of `⊗_p Λ`;
  - the antipode is the Dirichlet inverse: `∑ h_n(α, β)Xⁿ = 1/(1 − aX + cX²)` and
    `∑ (−1)ⁿ e_n(α, β)Xⁿ = 1 − aX + cX²`, Bell.lean's "fermionic inverse", and `μ = ζ ∘ S`;
  - the primitives `p_n` are the ghost components, the logarithmic derivative `D_log`, hence von
    Mangoldt;
  - a Hecke eigenform at `p` is a character that factors through `Λ₂ = Sym(α, β)`, its Satake
    parameters;
  - the parity braiding (super vector spaces) exchanges `h_n` and `e_n`, symmetric and exterior
    powers.

### 8.7 Euler factors as characters of the symmetric functions (5 Dec 2026)

**Done in Lean** (`S73/EulerHopf.lean`, standard axioms, STRUCTURES 1.52). Agreed by the owner on
5 Dec 2026 as the next step after §8.6.

- **`e_k ↦ h_k` is a coalgebra map** from the Cauchy coalgebra to TauCeti's Hopf algebra of
  symmetric functions `Λ` (`hCoalgHom`), because `Δh_n = ∑_{a+b=n} h_a ⊗ h_b`. This is the
  mechanism of §8.6's Bell map (`e_k ↦ e_{p^k}`) with a different target.
- **So `f ↦ ∑ f(h_n)Xⁿ` is a ring map** from the convolution algebra of `Λ` to power series
  (`hSeries`). Characters of `Λ` convolve as their series multiply: the Euler factor of a product
  of `L`-functions is the product of the Euler factors.
- **The antipode is the inverse Euler factor** (`hSeries_antipode_mul`,
  `coeff_hSeries_antipode`): `χ ∘ S` has series `∑ (−1)ⁿχ(e_n)Xⁿ`, the inverse of `∑ χ(h_n)Xⁿ`.
- **Hecke characters** (`heckeChar a c`: `e₁ ↦ a`, `e₂ ↦ c`, `e_{≥3} ↦ 0`) have antipode series
  `1 − aX + cX²` and series `1/(1 − aX + cX²)`. With Bell.lean's sieve: **if the Bell series of
  `f` at `p` is `1/(1 − aX + cX²)`, then `f(p^k) = h_k(α, β)`** with `α + β = a`, `αβ = c`
  (`apply_prime_pow_eq_heckeChar`; witness `ζ`, `h_k(1, 0) = 1`). Bell.lean's fermionic inverse
  is the antipode.

**Where the Dirichlet `L`-functions, eta quotients and Dedekind zeta sit.** They are already in the
corpus's `H²` package (S62 `H2Package.lean`, `IdealSum.lean`):
`L(H²(E_i × E_i), s) = ζ(s − 1)³ L(χ₋₄, s − 1) L(η(4z)⁶, s)`, and over `ℚ(i)` the algebraic part
is `ζ_{ℚ(i)}(s − 1)⁴`, a pole of order 4, one per curve (`tate_EiEi_ideals`). In the language of
`Λ`, each factor is a character, i.e. a Witt vector at each prime (`CauchyDirichlet/Witt.lean`):
- `ζ` is `[1]`, `L(χ₋₄)` is `[χ₋₄(p)]`, and `ζ_{ℚ(i)} = ζ · L(χ₋₄)` is their Witt sum
  `[1] + [χ₋₄(p)]`. At an inert prime this is `[1] + [−1] = V₂[1]`, the Verschiebung of residue
  degree 2 (`wittSeries_versch`).
- `H¹(E_i)`, the form `η(4z)²η(8z)²`, is `V = [α] + [β]`, a Hecke character as above.
- `H¹(E_i) ⊗ H¹(E_i)` is the Witt product `V · V` (`wittSeries_rankinSelberg`), the Rankin–Selberg
  square: `L(V ⊗ V, s) = ζ(s − 1) L(χ₋₄, s − 1) L(η(4z)⁶, s)`. So the Dirichlet `L`-function and
  the eta quotient `η(4z)⁶` are inside the Rankin–Selberg square.
- `H²` of an abelian surface is `λ²H¹`, and `H¹(E × E) = V + V`, so
  `H²(E × E) = λ²(V + V) = λ²V + V·V + λ²V`. This is the decomposition of `h2CharPoly`.

**Where the braiding sits: the four curves.** The braiding of the two factors of `E_i × E_i` is
the swap with the Koszul sign. On the cross term `Hom(E_i, E_i) ⊗ ℚ = ℚ ⊕ ℚi` of
`NS(E_i × E_i)`, the swap acts by the Rosati involution `φ ↦ φ^∨`, the transpose of a graph. For
a CM curve the Rosati involution is complex conjugation, which is also the action of
`Gal(ℚ(i)/ℚ)` on `End(E_i)`. So on the cross term the braiding and Galois agree:
- `Δ` (the class `1`) is fixed by both, and gives `ζ(s − 1)`;
- the class `i` (from `Γ_i`) is negated by both, and gives `L(χ₋₄, s − 1)`.
The four curves are therefore the two unit classes `E × 0`, `0 × E` (from `λ²V ⊕ λ²V`), the
braiding-even chord `Δ` and the braiding-odd chord `Γ_i`. The Dirichlet `L`-function `L(χ₋₄)` is the
`L`-function of the braiding-odd chord. Classical inputs, from memory: the Rosati involution of a
CM field is complex conjugation (Shimura–Taniyama); the transpose of a graph induces the dual
isogeny.

**Proposed next (not agreed).**
1. Lean: the swap on the cross term is the Rosati involution, conjugation on `ℤ[i]`, with the
   eigenclasses `Δ` and `Γ_i`, and the matching of signs with `χ₋₄`, on the corpus's four-curve
   objects (S43, S62 `GaloisTate`).
2. Lean: `H²(E × E) = λ²(V + V)` as an identity of Witt vectors, so that `h2CharPoly` becomes
   `λ²` of a Witt sum.
3. Climbing: `H^k(E^n) = λ^k(nV)`. `S_n`, and through it the braid group `B_n`, permutes the
   strands with Koszul signs. The Hodge ring of `E^n` is generated by divisors (Murasaki 1969 for
   powers; Imai 1976 for products; from memory), so every Hodge class is a product of chords
   between pairs of strands, each chord one of the four curves. This is the precise form of
   "four curves give everything" for `n` strands.


### 8.8 `Ext¹` by the cobar complex: power sums, Adams operations, Ribet classes (5 Dec 2026)

Handover from the S74 session (5 Dec 2026): on the owner's word, the Hopf-algebra and `Ext¹` work
of the corpus is done here. Lean, standard axioms, no `sorry`; three files.

**1. `S73/CobarExt.lean`: the cobar complex in low degree.** For grouplike `g, h` in a coalgebra
`C`, `R --d⁰--> C --d¹--> C ⊗ C` with `d⁰r = r(g − h)` and `d¹x = g ⊗ x − Δx + x ⊗ h`.
- `cobarD1_comp_cobarD0`: `d¹d⁰ = 0`. `ker_cobarD1`: the cocycles are Mathlib's
  `(g, h)`-skew-primitives. `sub_mem_skewPrimitive`: `g − h` is one.
- `Ext1 R g h` = cocycles modulo `R(g − h)` = `Ext¹_C(R_h, R_g)`: an extension with coaction
  `e₂ ↦ e₂ ⊗ h + e₁ ⊗ a` is coassociative iff `a` is `(g, h)`-skew-primitive, and a change of
  basis moves `a` by a multiple of `g − h`. This is the TODO of Mathlib's
  `RingTheory/Coalgebra/Primitive.lean`.
- `Ext1.map`, `Ext1.map_comp`, `Ext1.map_id`: functoriality along coalgebra maps.
- `ext1OneEquiv`: in a bialgebra `g = h = 1`, so `Ext¹(R, R) = Prim(B)`.

**2. `S73/LambdaExt.lean`: the symmetric functions.**
- `skewPrimitive_one_eq_span`: **the primitives of `Λ_ℚ` are the span of the power sums.** The
  proof uses `μ ∘ Δ`, an algebra map doubling each `p_n`. In `Λ_ℚ = ℚ[p₁, p₂, …]` it is
  `P ↦ P(2p)`, which multiplies the part of degree `d` in the `p`'s by `2^d`. A primitive has
  `μΔx = 2x`, so only `d = 1` survives.
- `ext1BasisPsum`: `Ext¹_Λ(ℚ, ℚ)` has basis `p₁, p₂, …`.
- `adams`, `adamsBialgHom`, `adams_one`, `adams_comp`: the Adams operation `ψⁿ`
  (`p_k ↦ p_{nk}`) is a bialgebra map, `ψ¹ = id`, `ψᵐψⁿ = ψ^{mn}`. `ext1_adams_basis`: on
  `Ext¹` it sends `[p_k]` to `[p_{nk}]`.

**3. `S73/GroupExt.lean`: group cohomology as comodule `Ext¹`.** For a finite group `G` the
decomposition coalgebra of §8.6 (`Δe_m = ∑_{ab = m} e_a ⊗ e_b`) is `𝒪(G)`, the functions on `G`:
`ev2_comul` says `(Δf)(a, b) = f(ab)`. The construction that gave the Dirichlet algebra for `ℕ+`
gives `𝒪(G)` for a finite group.
- `isGroupLike_charElem`: characters `ψ : G →* κ` are grouplike.
- `mem_cocycles₁_iff_mem_skewPrimitive`: Mathlib's 1-cocycles of `κ(ψ)` (S74's `charRep ψ`) are
  the `(ψ, 1)`-skew-primitives. The cocycle law `c(ab) = ψ(a)c(b) + c(a)` is `Δc = ψ ⊗ c + c ⊗ 1`
  in coordinates. `mem_coboundaries₁_iff`: the coboundaries are `κ(ψ − 1)`.
- `h1EquivExt1`, `h1EquivExt1_H1π`: `H¹(G, κ(ψ)) ≅ Ext¹_{𝒪(G)}(κ, κ_ψ)`.
- `ribet_ext1`: for finite `G`, S74's Ribet class (`GaloisSelmer/RibetClass.lean`, imported
  read-only) is a nonzero comodule `Ext¹` class: the reduction of the walk lattice is a non-split
  extension of `𝒪(G)`-comodules.

**Reading.**
- *Characters and primitives of `Λ`.* A character of `Λ` is an Euler factor (§8.7), and a
  primitive is an infinitesimal character, a derivation at the counit. On the Euler factor with
  Satake parameters `α, β`, `p_n ↦ αⁿ + βⁿ`, the coefficient of `Xⁿ/n` in
  `log 1/((1 − αX)(1 − βX))`. So `Ext¹_Λ(ℚ, ℚ)` has the von Mangoldt coordinates as basis:
  `−L′/L = ∑ Λ_f(n)n^{−s}` with `Λ_f(pⁿ) = (αⁿ + βⁿ) log p`, `Λ = μ ⋆ D_log ζ` of DICTIONARY §14.
  Newton's identity `log H(X) = ∑ p_n Xⁿ/n` is the logarithm from characters to primitives.
- *Adams operations.* On characters `ψⁿ` raises the Satake parameters to the `n`-th power. This is
  the Euler factor at a prime of residue degree `n` over the base, Frobenius `F_n` on the big Witt
  vectors. Witt.lean's Verschiebung `V_n` is the other half, induction from degree `n`, with
  `F_nV_n = n`.
- *Tannakian reading.* For a finite quotient `G` of `Gal(ℚ̄/ℚ)` through which `ρ̄` factors,
  representations of `G` are `𝒪(G)`-comodules, and `H¹` is comodule `Ext¹`. Restriction to a
  decomposition or inertia group is `Ext1.map` along `𝒪(G) → 𝒪(H)`. The cycle class map is a
  realisation functor of the same kind, and mixed Tate motives are comodules over a graded Hopf
  algebra (Deligne–Goncharov 2005, Brown 2012), whose `Ext¹` holds the classes of `K`-theory. For
  `V_f` of weight 4 the motivic side is conjectural (Bloch–Kato, Beilinson).

**Links that reached classical results.**
- The §8.6 coalgebra, specialised to a finite group, gave `H¹ = Ext¹_{𝒪(G)}` (Jantzen I.4
  `[memory]`).
- The doubling map `μΔ` gave "the primitives of `Λ_ℚ` are the power sums" (Geissinger 1977,
  Zelevinsky 1981, Macdonald I.5 `[memory]`).
- The power-sum presentation gave the Adams operations and their composition law (Adams 1962;
  on `Λ`, Hazewinkel `[memory]`).

**Not done.**
- Profinite `G`: S74's `extFun_eq_of_dvd` inflates the Ribet class from the finite image in
  `GL₂(O/ϖ det P)`, but `ribet_ext1` is stated for finite `G`, and inflation is not formalised.
- Higher `Ext` (cobar `d²`), and the coalgebra map `𝒪(G) → 𝒪(H)` of a group map `H → G`.

**Proposed next (5 Dec 2026, not agreed).**
- **(A) Hopf invariant one by Adams operations** (handover item 4). `X = S^{2n} ∪_f e^{4n}`, where
  `f` is the attaching map; the Hopf fibrations give `n = 1, 2, 4`. `K̃(X)` has basis `x, y` with
  `x² = hy` (`h` the Hopf invariant), `ψᵏx = kⁿx + μ_k y` and `ψᵏy = k^{2n}y`. Then
  `ψ²ψ³ = ψ³ψ²` and `ψ²x ≡ x² mod 2` force `n ∈ {1, 2, 4}` when `h` is odd (Adams–Atiyah 1966).
  The step is algebra, and `adams_comp` is the `Λ` form of the commutation used.
  `K⁰(BU) ↔ Λ` (`H_*(BU; ℤ) ≅ Λ` as Hopf algebras) is the classical bridge, cited.
- **(B) Restriction and local conditions.** `𝒪(G) → 𝒪(H)` for `H → G`, inflation from a finite
  quotient, and S74's local conditions (`res_D`, `res_I`) as `Ext1.map`.
- **(C) Adams' `h_i`.** `Ext¹` over the dual Steenrod algebra `A_*` is spanned by the classes of
  the primitives `ξ₁^{2^i}`, and Adams (1960) showed that `h_i` survives only for `i ≤ 3`. This
  needs Milnor's `A_*` as a Hopf algebra, which is not yet in our libraries (to be checked by
  listing).

### 8.9 The attaching map as an extension: ψ-cocycles, the e-invariant, Hopf invariant one (5 Dec 2026)

The owner chose proposal (A) of §8.8 on 5 Dec 2026.

**Scan (5 Dec 2026, listed).** Octo found nothing for "Hopf invariant" or "Adams operations".
A grep of TauCeti found the following:
- `AlgebraicTopology/HopfInvariant/AdamsOperation.lean`: the Adams–Atiyah test
  `eq_one_or_eq_two_or_eq_four_of_adamsOperation`, from `ψ²`, `ψ³` on a basis `x, y` with
  `x² = hy`.
- `HopfInvariant/PowerDivisibility.lean` and `NumberTheory/Multiplicity.lean`:
  `2ʳ ∣ 3ʳ − 1 ⟺ r ∈ {0, 1, 2, 4}`.
- `RingTheory/LambdaRing/Adams.lean`: pre-λ structures and their Adams operations, with
  `ψ²x = x² − 2λ²x`.
- `Topology/Constructions/HopfConstruction.lean`: the Hopf maps `S³ → S²` and `S⁷ → S⁴`.

Mathlib has none of these. The test itself is therefore not re-proved here; we use it.

**Lean: `S73/HopfEInvariant.lean`** (standard axioms, no `sorry`).
- *ψ-cocycles.* For `X = S^{2r} ∪_f e^{4r}`, `K̃(X)` is an extension of ψ-modules
  `0 → ℤ(2r) → K̃(X) → ℤ(r) → 0` with `ψᵏx = kʳx + b_k y`. Then `ψᵏψˡ = ψᵏˡ` on `x` is the
  cocycle law `b(kl) = lʳb(k) + k²ʳb(l)` (`IsPsiCocycle`, `TwoCell.isPsiCocycle_of_comp`). A
  change of basis `x ↦ x + cy` adds `c(k²ʳ − kʳ)` (`cob`).
- *The e-invariant.* Every cocycle of weight `r ≥ 1` is `b(k) = e(k²ʳ − kʳ)`, with one rational
  `e = b(2)/m(r)` and `m(r) = 2ʳ(2ʳ − 1)` (`cocycle_eq_eInv`). It is a coboundary iff `e ∈ ℤ`
  (`isCoboundary_iff`, `eInv_add_cob`). So `e mod ℤ` is the class of the extension, the unstable
  form of Adams' e-invariant.
- *Non-split.* If `b(2)` is odd, the extension is non-split (`not_isCoboundary_of_odd`). By
  `ψ²x ≡ x²`, `b(2) ≡ h (mod 2)`, so an odd Hopf invariant makes the ψ-extension non-split.
- *Classification.* For `r ≥ 1`, a cocycle with `b(2)` odd exists iff `r ∈ {1, 2, 4}`
  (`exists_odd_cocycle_iff`). One direction is TauCeti's arithmetic. The other is
  `gen r k = kʳ(kʳ − 1)/m(r)`, which is integral because `m(r) ∣ kʳ(kʳ − 1)` for every `k`
  (`m = 2, 12, 240`; `m_dvd`, checked in `ZMod m` by `decide +kernel`).
- *The extension group.* For `r ∈ {1, 2, 4}` the e-invariants are exactly `(1/m(r))ℤ`
  (`exists_cocycle_eInv_iff`). So these ψ-extensions (split over `ℤ`) form `ℤ/2`, `ℤ/12`,
  `ℤ/240`. For `r = 3` the group is smaller: `1/56` is not attained
  (`not_exists_cocycle_three`).
- *Two-cell ψ-rings and sharpness.* `TwoCell h` is `ℤx ⊕ ℤy` with `x² = hy` and `xy = y² = 0`.
  On it, `psi` is multiplicative (`psi_mul`) and satisfies `ψᵏψˡ = ψᵏˡ` for a cocycle
  (`psi_comp`). **`adamsAtiyah_hypotheses_iff`**: the hypotheses of TauCeti's test can be met
  with odd `h` iff `r ∈ {1, 2, 4}`, so the test is sharp. For `r = 1`, `gen 1 k = C(k, 2)`
  (`gen_one`) is exactly `K̃(ℂP²)`, since `ψᵏL = Lᵏ` and `x = L − 1`.

**Reading.**
- *The attaching map as a non-split extension* (handover item 4). `f` determines the class
  `e(f) ∈ ℚ/ℤ` of the ψ-module `K̃(C_f)`. This runs parallel to Ribet (§8.8, S74):
  - Ribet: a congruence gives a non-split lattice, and so a nonzero `Ext¹`.
  - Here: an odd Hopf invariant gives an odd `b(2)`, and so a non-split ψ-extension with
    `v₂(e) = −r`.
- *The same skew-primitive law.* Write `χ_w(k) = kʷ` for the characters of the multiplicative
  monoid. Then `b(kl) = k²ʳb(l) + b(k)lʳ` is the `(χ_{2r}, χ_r)`-skew-primitive law of
  `GroupExt.mem_skewPrimitive_iff`, with coboundary `χ_{2r} − χ_r = g − h` as in
  `CobarExt.sub_mem_skewPrimitive`. So an e-invariant cocycle is a cobar `Ext¹` class for the
  divisor coalgebra of `ℕ+` (§8.6), completed, since `b` has infinite support.
  - In the corpus's language, `b = e(χ_{2r} − χ_r)` has Dirichlet series
    `e(ζ(s − 2r) − ζ(s − r))`.
  - In weight 0 the cocycles are the additive functions `ℓ(kl) = ℓ(k) + ℓ(l)` (`log`, `v_p`), the
    data of the derivations `D_ℓ` (DICTIONARY §14).
  - In weight `r ≥ 1` every cocycle is a rational coboundary. The topology is the integrality
    defect `e mod ℤ`.
- *The numbers.* `m(4) = 240` is the order of `π₇ˢ` (all image of `J`, Adams) and the constant of
  `E₄ = 1 + 240∑σ₃(n)qⁿ`, with `240 = −8/B₄`. `m(2) = 12` is half of `|π₃ˢ| = 24`, and the real
  refinement accounts for the factor 2 (Adams, *J(X) IV*). Both are recorded `[memory]` as
  parallels. Only the unstable ψ-module computation is a theorem here.

**Not done.**
- `K(X)` of a CW complex is cited, not constructed. TauCeti's Hopf construction gives the maps but
  no K-theory.
- The octonionic map `S¹⁵ → S⁸` is not in TauCeti's construction, which covers `ℂ` and `ℍ`.

**Proposed next (not agreed).**
- **(A′, taken 5 Dec 2026: §8.10)** Build `K(ℂP²) = ℤ[x]/(x³)` as a pre-λ ring from TauCeti's monoid-algebra λ-structure
  (`ψᵏ[m] = [m]ᵏ`). Derive `ψᵏx = kx + C(k, 2)x²` from TauCeti's `adams`, so the `r = 1` witness
  comes from λ-ring theory rather than by hand.
- **(A″)** The stable e-invariant: the real refinement (`m(2) = 12` against 24), and the link of
  the denominators of `ζ(1 − 2s)` to the image of `J`, as conjectures and parallels for PHYSICS-LINKS
  or a note.

### 8.10 `K(ℂP²)` as a λ-ring: the `r = 1` witness from TauCeti's Adams operations (5 Dec 2026)

The owner chose proposal (A′) of §8.9 on 5 Dec 2026.

**Scan (5 Dec 2026, listed).** In `TauCeti/RingTheory/LambdaRing/`:
- `Basic.lean`: pre-λ structures, line elements, λ-ideals, `quotient`, `quotientMk`.
- `MonoidAlgebra.lean`: the line-monomial structure on `ℤ[M]`.
- `Adams.lean`: `adams`, Newton's recurrence, `adams_two`, `IsLine.adams_eq_pow`.
- `Binomial.lean`, `Gamma.lean`, `LocallyConstant.lean`.

None of these files has a K-group of a space, or the laws `ψᵏψˡ = ψᵏˡ` and multiplicativity of
`ψᵏ`. `Adams.lean` says those hold for special λ-rings and are "not proved here".

**Lean: `S73/ComplexProjectiveK.lean`** (standard axioms, no `sorry`).
- *Line-generated pre-λ rings* (`IsLineGenerating`). Suppose `R` is additively generated by line
  elements closed under products. Then `ψᵏ` is multiplicative (`adams_mul`) and
  `ψᵏ ∘ ψˡ = ψᵏˡ` (`adams_adams`), because `ψᵏ l = lᵏ` on lines.
  - Witnesses: TauCeti's line-monomial `ℤ[M]` (`isLineGenerating_lineMonomial`) and `K(ℂP²)`
    (`isLineGenerating_K`).
- *The λ-ideal.* `(L − 1)³` generates a λ-ideal of TauCeti's line-monomial `ℤ[L]`
  (`isLambdaIdeal_cube`).
  - Additively the ideal is spanned by `Lᵐ(L − 1)³`.
  - The total operation of each spanning element is `1` modulo the ideal by one identity
    (`key_identity`): `(1 + u³s)(1 + us)³ − (1 + u²s)³(1 + s) = (u − 1)³ · s(1 − u³s²)`.
- *`K(ℂP²) = ℤ[L]/((L − 1)³)`* (`K`, with `lam` TauCeti's quotient structure). With `x = L − 1`:
  - `ψᵏ x = k x + C(k, 2) x²` (`adams_x`);
  - `ψᵏ x² = k² x²` (`adams_x_sq`);
  - `λ² x = −x` (`lambda_two_x`);
  - `ψ² x − x² = −2λ² x = 2x` (`adams_two_x`). The first equality is TauCeti's `adams_two`, which
    holds in every pre-λ ring. It is the reason the congruence `b(2) ≡ h (mod 2)` of §8.9 holds.
- *The basis.* `1, x, x²` is a `ℤ`-basis (`basisK`). The coefficients are read off by the matrix
  representation `L ↦ 1 + N`, `N³ = 0` (`toMat`, `toMat_combo`).
- *`K̃(ℂP²)` is the two-cell ψ-ring.* `e : TwoCell 1 → K` is injective (`e_injective`) and
  multiplicative (`e_mul`), and its image is the kernel of the rank (`mem_range_e_iff`).
  - TauCeti's `ψᵏ` restricts to `TwoCell.psi 1 k (gen 1 k)` (`adams_e`).
  - So the `r = 1` witness of `adamsAtiyah_hypotheses_iff` (§8.9) is the Adams operations of
    `K(ℂP²)`, no longer written by hand.
  - The cocycle law for `C(k, 2)` follows from `ψᵏψˡ = ψᵏˡ` (`isPsiCocycle_gen_one_of_lambda`).

**Reading.**
- The cocycle law of §8.9 is, in weight 1, the composition law of a λ-ring. The off-diagonal
  entry `C(k, 2)` is the second Taylor coefficient of `k ↦ (1 + x)ᵏ`, the character `χ_k(L) = Lᵏ`
  expanded at `L = 1`.
- Over `ℚ`, `c = log L = x − x²/2` gives `ψᵏc = kc` and `ψᵏc² = k²c²`. That is the rational
  coboundary of §8.9 with `e = 1/2`: the e-invariant of `ℂP²` is the Chern-character correction
  (Adams, *J(X) IV*) `[memory]`. Not in Lean: it needs `K ⊗ ℚ`.
- The λ-ideal identity is a third finite difference. `m ↦ log(1 + uᵐs)` is a polynomial of degree
  ≤ 2 in `m` modulo `(u − 1)³`, and the alternating sum with weights `1, −3, 3, −1` kills it. The
  same argument, with `n + 1` in place of 3, should give `(L − 1)^{n+1}` for every `ℂPⁿ`.

**Not done.**
- `ℂPⁿ` for general `n` (the finite-difference identity at order `n + 1`).
- The `r = 2` and `r = 4` witnesses from geometry. `ℍP²` needs the quaternionic line, for
  example `L + L⁻¹ − 2` in `K(ℂP⁵)` over the Laurent ring `ℤ[L, L⁻¹]`. `𝕆P²` is not reached by
  line bundles of a torus in this way.
- Special λ-ring axioms for `lam`: only the pre-λ structure is used.

**Proposed next (not agreed).**
- **(A‴, taken 5 Dec 2026: §8.11)** `K(ℂPⁿ)` for all `n` by the finite-difference identity, then
  `ℍP²` inside `K(ℂP⁵)`. This would give the `r = 2` witness `gen 2 k = k²(k² − 1)/12` from
  TauCeti's Adams operations.
- **(B)**, **(C)** of §8.8, and the four-curves choice of §8.7, are still open.

### 8.11 `K(ℂPⁿ)` for all `n`, and `K(ℍP²)` inside `K(ℂP⁵)`: the `r = 2` witness (5 Dec 2026)

The owner chose proposal (A‴) of §8.10 on 5 Dec 2026.

**Scan (5 Dec 2026, listed).**
- TauCeti `RingTheory/LambdaRing/` (the six files listed in §8.10) has no K-group of `ℂPⁿ` or
  `ℍPⁿ`. It uses `rescale` only in two places:
  - `MonoidAlgebra.lean`: the total operation of `c[m]` is the binomial series rescaled by `[m]`;
  - `Adams.lean`: `rescale (−1)`.

  There is no general `λ_t(ℓz) = λ_{ℓt}(z)`.
- Mathlib (octo, then grep): `AdjoinRoot.powerBasis'` (the power basis of `R[X]/(g)` for monic
  `g`), `PowerSeries.rescale`, `rescale_rescale`, `coeff_rescale`, `Ideal.mem_span_singleton_mul`,
  `sub_one_dvd_pow_sub_one`.
- Our corpus: `ℍP` and `ℂPⁿ` appear only in S73 docs and in comments of `HopfEInvariant` and
  `HopfFlow`.

**Lean: `S73/ProjectiveK.lean`** (standard axioms, no `sorry`).
- *Twisting by a line* (`IsLineGenerating.totalSeries_mul`). In a line-generated pre-λ ring,
  `λ_t(ℓz) = λ_{ℓt}(z)` for a generating line `ℓ` and every `z`.
  - Proof: on a line `a`, both sides are `1 + ℓa t`, and both sides turn sums into products.
  - Consequence (`IsLineGenerating.isLine_inv`): if `ℓℓ′ = 1`, then `ℓ′` is a line. Rescale
    `λ_t(ℓℓ′) = 1 + t` by `ℓ′`.
- *Powers of `ℓ − 1`* (`isLambdaIdeal_span_mul`, `isLambdaIdeal_span_pow`). If `I` is a λ-ideal,
  so is `(ℓ − 1)I`.
  - For `y = (ℓ − 1)z` with `z ∈ I` we have `λ_t(y) λ_t(z) = λ_t(ℓz) = λ_{ℓt}(z)`.
  - The `k`-th coefficients of `λ_{ℓt}(z)` and `λ_t(z)` differ by `(ℓᵏ − 1)λᵏz`, which lies in
    `(ℓ − 1)I`.
  - Cancel the unit `λ_t(z)`. Induction from `I = ⊤` then gives `(ℓ − 1)ᴺ` for every `N`.
  - This replaces the finite-difference identity proposed in §8.10: each factor `ℓ − 1` takes
    one difference.
- *Quotients* (`IsLineGenerating.quotient`). Line generation passes to the quotient by any
  λ-ideal.
- *`K(ℂPⁿ) = ℤ[L]/((L − 1)^{n+1})`* (`KP n`, with `lam n` TauCeti's quotient structure), for
  every `n`. With `x = L − 1`:
  - `ψᵏ` is a ring map (`adamsRingHom`), and `ψᵏψˡ = ψᵏˡ` (`adams_adams`);
  - `ψᵏ x = (1 + x)ᵏ − 1` (`adams_x`), and `ψᵏ xʲ = ((1 + x)ᵏ − 1)ʲ` (`adams_x_pow`);
  - `ψᵏ xʲ = kʲ xʲ + x^{j+1}w` (`adams_x_pow_triangular`): the eigenvalue `kʲ` on the `2j`-cell;
  - `λ^{i+1} x = (−1)ⁱ x` (`lambda_succ_x`), from `λ_t(x) = (1 + Lt)/(1 + t)`.
- *The basis.* `K(ℂPⁿ) ≅ ℤ[X]/(X^{n+1})` as rings, with `L ↦ 1 + X` (`equivAdj`). Mathlib's
  power basis of a monic polynomial then gives the basis `1, x, …, xⁿ` (`basisP`,
  `basisP_apply`). This replaces the `3 × 3` matrices of §8.10.
- *`K(ℍP²)` inside `K(ℂP⁵)`.*
  - `L` is a unit with `L⁻¹ = 1 − x + x² − x³ + x⁴ − x⁵` (`uInv`, `u_mul_uInv`). The inverse is a
    line by twisting (`isLine_uInv`), so no Laurent ring is needed.
  - `y = L + L⁻¹ − 2 = x² − x³ + x⁴ − x⁵`, with `y² = x⁴ − 2x⁵` and `y³ = 0` (`y_eq`, `y_sq_eq`,
    `y_cube`).
  - `ψᵏ y = k² y + gen 2 k · y²`, with `gen 2 k = k²(k² − 1)/12` (`adams_y`). The proof is the
    Chebyshev recursion `aᵏ⁺² + bᵏ⁺² = (a + b)(aᵏ⁺¹ + bᵏ⁺¹) − (aᵏ + bᵏ)` for `ab = 1`
    (`pow_add_pow_of_mul_eq_one`). The second difference of `k²(k² − 1)/12` is `k²`
    (`gen_two_rec`).
  - `ψᵏ y² = k⁴ y²` (`adams_y_sq`).
  - `λ_t(y) = 1 + yt/(1 + t)²` (`totalSeries_y`), so `λ^{i+1} y = (−1)ⁱ(i + 1) y`
    (`lambda_succ_y`).
  - TauCeti's `adams_two` gives `ψ² y − y² = −2λ² y = 4y` (`adams_two_y`), which is the Hopf
    invariant one congruence for `ℍP²`.
- *`K̃(ℍP²)` is the two-cell ψ-ring of weight 2.* `eH : TwoCell 1 → K(ℂP⁵)` sends
  `(a, c) ↦ a y + c y²`.
  - It is injective by the basis (`eH_injective`) and multiplicative (`eH_mul`).
  - TauCeti's `ψᵏ` restricts to `TwoCell.psi 2 k (gen 2 k)` (`adams_eH`).
  - So the `r = 2` witness of `adamsAtiyah_hypotheses_iff` (§8.9) is the Adams operations of
    `K(ℂP⁵)`. Its cocycle law follows from `ψᵏψˡ = ψᵏˡ` (`isPsiCocycle_gen_two_of_lambda`).

**Reading.**
- Topologically, `y` is the class of the quaternionic line bundle pulled back along
  `ℂP⁵ → ℍP²`, where it splits as `L ⊕ L̄` `[memory]`. The map is not in Lean; `ℤy + ℤy²` is its
  algebraic image.
- The e-invariants are read off the Chern character (exact series by sympy, not in Lean):
  - `ℂP²`: with `c = log L`, `x = e^c − 1 = c + c²/2 + …`, so `e = 1/2`.
  - `ℍP²`: `y = e^c + e^{−c} − 2 = c² + c⁴/12 + …`, and `c² = y − y²/12 + y³/90`. So
    `e = 1/12 = 2/4!`, matching `eInv 2 (gen 2) = gen 2 2 / m(2)` of §8.9.
- Where `𝕆P²` would sit: in `K(ℂPⁿ) ⊗ ℚ`, a class with ψ-weights 4 and 8 only is
  `αc⁴ + βc⁸`. Since `c⁴ = x⁴ − 2x⁵ + (17/6)x⁶ − …` and `c⁸` starts at `x⁸`, integrality forces
  `6 ∣ α`. In `ℤ[y]`, `c⁴ = y² − y³/6 + …` has the same `6`. We expect, without proof, that no
  weight-4 two-cell piece with Hopf invariant one sits inside these rings.
- The ideal argument is the multiplicative form of the finite difference of §8.10: twisting by
  `ℓ` shifts `m ↦ m + 1` in `λ_t(Lᵐ) = 1 + Lᵐt`, and each factor `ℓ − 1` differences once.

**Not done.**
- `𝕆P²` (`r = 4`): if the expectation in the reading holds, it needs a λ-ring beyond line
  bundles, for example from representations of `Spin(9)` and `F₄`, as `𝕆P² = F₄/Spin(9)`
  `[memory]`.
- `K(ℍPⁿ)` for general `n`.
- The map `ℂP⁵ → ℍP²`, and that `ℤ[y]` is all of `K(ℍP²)`; both need topology.
- The special λ-ring axioms for `lam n`: only the pre-λ structure is used.

**Proposed next (not agreed).**
- **(A⁗)** `K(ℍPⁿ) ⊂ K(ℂP^{2n+1})` for every `n`: `y^{n+1} = 0`, ψᵏ by the same Chebyshev
  recursion, `λ_t(y) = 1 + yt/(1 + t)²` unchanged, and the basis `1, y, …, yⁿ`. Taken 5 Dec
  2026: §8.12.
- **(A″)** of §8.9, **(B)**, **(C)** of §8.8, and the four-curves choice of §8.7, are still
  open.

### 8.12 `K(ℍPⁿ)` inside `K(ℂP^{2n+1})` for every `n`: the conjugation invariants (5 Dec 2026)

The owner chose (A⁗) of §8.11 on 5 Dec 2026 ("continue for all n").

**Scan (5 Dec 2026, listed).**
- TauCeti `RingTheory/LambdaRing/Basic.lean`: `IsLambdaSubring`, `restrict`,
  `PreLambdaHom.ofClosure`, `map_totalSeries_eq_of_closure`. There is nothing on fixed points of
  an involution or descent. `Adams.lean` defines `ψ_t = −t λ_{−t}′/λ_{−t}`, a logarithmic
  derivative, with Newton's identity; `ψᵏψˡ = ψᵏˡ` is left to special λ-rings.
- Mathlib: `Polynomial.Chebyshev.C` (Vieta–Lucas: `C₀ = 2`, `C₁ = X`, `C_{n+2} = XC_{n+1} − C_n`)
  with `C_mul : C_{mn} = C_m ∘ C_n`; `RingHom.eqLocus`; `mul_neg_geom_sum`;
  `Fintype.linearIndependent_iff`.
- grep `Chebyshev` in TauCeti: only Chebyshev's inequality (measure theory). In the corpus:
  `ProjectiveK` (§8.11) and the "Chebyshev weight" `P₁₂(t, p)` of `Hub/TauTermByTerm.lean`
  (read only).
- DeepMind PaperLib (`google-deepmind/formal-papers`, read 5 Dec 2026, after the Lean below was
  written): `RingTheory/WittVector/LambdaRing/Basic.lean` has the untruncated statement on
  PaperLib's own `PreLambdaRing` class. The fixed subring `laurentInvFixed` of `T ↦ T⁻¹` on
  `ℤ[T, T⁻¹]` is a λ-subring, `chebyshevFixedEquiv : ℤ[X] ≃+* laurentInvFixed` sends
  `X ↦ T + T⁻¹`, and `chebyshev_adamsOp_X` gives `ψᵐX = D_m(X, 1)` (Dickson). That is
  `R(SU(2)) = R(T)^W` with Adams operations; `QuaternionicK` is the truncated statement at every
  `n`, on TauCeti's structure, with the socle argument for the invariants.

**Lean: `S73/QuaternionicK.lean`** (standard axioms, no `sorry`).
- *`L⁻¹` in `K(ℂPᵐ)`*: `v m = ∑_{j ≤ m} (−x)ʲ` (`u_mul_v`), a line by twisting (`isLine_v`,
  `isLine_v_pow`).
- *The socle*: `xᵐ L⁻ʲ = xᵐ` (`x_pow_mul_v_pow`), and `c xᵐ = 0` forces `c = 0`
  (`eq_zero_of_zsmul_x_pow`).
- *`y = L + L⁻¹ − 2 = x² L⁻¹`* in `K(ℂP^{2n+1})` (`y_eq_mul`), so `y^{n+1} = 0` (`y_pow_succ`).
  - `λ_t(y) = 1 + yt/(1 + t)²` (`totalSeries_y`).
  - Hence `λ^{i+1}y = (−1)ⁱ(i + 1)y` (`lambda_succ_y`) and `ψ²y − y² = 4y` (`adams_two_y`), for
    every `n`.
- *Chebyshev.* `cheb k ∈ ℤ[Y]` satisfies `aᵏ + bᵏ = 2 + cheb k (a + b − 2)` whenever `ab = 1`
  (`pow_add_pow_eq_cheb`). It is Mathlib's `C_k(Y + 2) − 2` (`cheb_eq_chebyshevC`), and
  `ψᵏy = cheb k (y)` (`adams_y`).
  - The coefficients are explicit (`coeff_cheb`): `Y^{j+1}` has coefficient
    `C(k + j + 1, 2j + 2) + C(k + j, 2j + 2)`. The proof applies Pascal twice (`choose_two_step`)
    in a two-step induction.
  - The leading coefficient is `1`, in degree `k` (`coeff_cheb_self`). The first two
    coefficients are `k²` and `gen 2 k` (`cheb_eq`, `adams_y_eq_gen`).
  - `ψᵏ yʲ = k^{2j} yʲ + y^{j+1} Q(y)` (`adams_y_pow_triangular`): the Adams eigenvalue `k^{2j}`
    on the `4j`-cell.
- *The embedding* `ofAdjH : ℤ[Y]/(Y^{n+1}) → K(ℂP^{2n+1})`, `Y ↦ y`, is injective
  (`ofAdjH_injective`). The proof is `linearIndependent_y`, a socle argument: multiplying by
  `x^{2(n−i)+1}` kills `y^{i′}` for `i′ > i` and sends `yⁱ` to `x^{2n+1}`.
- *Conjugation* `conj m : L ↦ L⁻¹` is an involution (`conj_conj`) and a λ-ring endomorphism
  (`conjHom`, by `PreLambdaHom.ofClosure`: it sends the line `Lᵃ` to the line `L⁻ᵃ`).
  - Its fixed subring is a λ-subring (`isLambdaSubring_fixedConj`) and equals `ℤ[y]`
    (`fixedConj_eq_range`).
  - So `ℤ[y]` is a λ-subring (`isLambdaSubring_range`) and every `λⁱ(yʲ)` is a polynomial in `y`
    (`lambda_y_pow_mem`).
  - `K(ℍPⁿ)` carries TauCeti's restricted structure (`lamH`), and
    `equivH : ℤ[Y]/(Y^{n+1}) ≃+* ℤ[y]`.
  - Proof of `fixedConj_eq_range`, by descending induction on the `x`-adic order `a` of an
    invariant `z = xᵃ(c + xw)`. Conjugation sends `x` to `−xL⁻¹`, so `σz = xᵃ((−1)ᵃc + x(…))`.
    - Odd `a`: multiplying `σz = z` by `x^{2n+1−a}` gives `2c x^{2n+1} = 0`, so `c = 0`
      (`int_eq_zero_of_conj`).
    - Even `a = 2b`: `z − c yᵇ` is invariant of order greater than `a`.

**Reading.**
- *Weyl group.* Conjugation is the Weyl group `ℤ/2` of `SU(2)` acting on its torus.
  - The untruncated statement is `R(SU(2)) = R(T)^W = ℤ[L + L⁻¹]`.
  - Atiyah–Segal (1969) gives `K(BG) = R(G)^∧`, with `BU(1) = ℂP^∞` and `BSU(2) = ℍP^∞`
    `[memory]`.
  - `fixedConj_eq_range` is the same statement at every finite stage.
- *Parity.* On the associated graded `xᵃ/x^{a+1}`, conjugation acts by `(−1)ᵃ`, and `K(ℍPⁿ)` is
  the even part. This has the shape of S49's `(−1)^F`.
- *Hecke.* Put `L = e^{iθ_p}`, the unitary Satake parameter `α_p/p^{(k−1)/2}` of a weight-`k`
  eigenform.
  - Then `y + 2 = a_p/p^{(k−1)/2}`, and `ψʲ(y + 2) = 2cos jθ_p`: power sums, the coefficients of
    `−L′/L`.
  - `λ_{−t}(y + 2) = 1 − a_p p^{−(k−1)/2}t + t²` is the inverse local factor.
  - The Eichler–Selberg weight `P_k(t, p)` of `Hub/TauTermByTerm.lean` is `h_{k−2}(α, β)` with
    `α + β = t`, `αβ = p`: a symmetric power of the same two-line class.
  - `SU(2)` is the Sato–Tate group of a non-CM curve `[memory]`.
- *ζ-values.* §8.9's groups are `ℤ/12` and `ℤ/240`, and `12 = −1/ζ(−1)`, `240 = 2/ζ(−3)`. The
  latter is the coefficient in `E₄ = Θ_{E₈}`. Adams (*On the groups J(X)* IV, 1966) ties the
  e-invariant on the image of `J` to Bernoulli denominators `[memory]`.
- *Composition.* On `y + 2`, `ψᵏψˡ = ψᵏˡ` is Mathlib's `C_mul`.

**Not done.**
- `𝕆P²`.
- The map `ℂP^{2n+1} → ℍPⁿ`, and that `ℤ[y]` is all of `K(ℍPⁿ)`: both need topology.
- The special λ-ring axioms.
- The untruncated `R(SU(2))`.

**How this enters the central objects (proposal, 5 Dec 2026; P1–P3 taken at the owner's request,
5 Dec 2026: §8.13).**
- **P1, the Witt reading of the Bell hub.** `λ_t : (R, +) → (1 + tR⟦t⟧, ×)` sends sums to
  products, like `r ↦ η^r` (ETA-MONOID), `L ↦ Θ_L` on `⊕`, and Euler products. TauCeti's `ψ_t` is
  the logarithmic derivative, the λ-ring form of `Λ = μ ⋆ D_log ζ` (DICTIONARY §14).
  - Lean target: for two lines `α, β` in TauCeti's line-monomial ring, `λ_{−t}(α + β)` is the
    inverse Euler factor, and `ψʲ(α + β) = αʲ + βʲ` are the coefficients of `−t d/dt log`.
  - Tie these to `EulerHopf` (§8.7) and `CauchyDirichlet/LogDerivation`.
- **P2, `H² = λ²(V ⊕ V)` for the central object.** Over `ℚ(i)`, `H¹(E_i) = φ + φ̄` (two lines).
  - Then `λ²(2φ + 2φ̄) = φ² + φ̄² + 4φφ̄`, and with `φφ̄ = N` this is the factorisation of
    `LH2Gauss`: `ζ_{ℚ(i)}(s − 1)⁴ L(ψ, s) L(ψ̄, s)` with `ψ = φ²`.
  - The `4` is the multiplicity of the line `N`: rank NS, the four curves.
  - Lean target: the `λ²` identity in a line-generated ring, then the Euler factors against
    `LH2Gauss_eq`.
- **P3, swap = Rosati = Galois = Weyl.** `σ : φ ↔ φ̄` (`φ̄ = Nφ⁻¹`) is conjugation `L ↦ L⁻¹` up to
  the norm twist. Descent from `ℚ(i)` to `ℚ` is `fixedConj_eq_range` in that ring.
  - This is the four-curves choice of §8.7, now with a Lean template: `conjHom`,
    `isLambdaSubring_fixedConj`.
- **P4, parity.** Record `σ = (−1)ᵃ` on the associated graded as a STRUCTURES parity instance
  next to S49. Taken: §8.16, STRUCTURES 1.62.
- **P5, ζ-values.** A Lean bridge `HopfEInvariant.m 2 = −1/ζ(−1)` and `m 4 = 2/ζ(−3)`, by
  Mathlib's `riemannZeta_neg_nat_eq_bernoulli`. It links §8.9 to the Eisenstein table and the
  `E₈` base. Taken: §8.17, STRUCTURES 1.63.
- **Home.** The generic lemmas could move into one reusable file outside `Hub/`: twisting,
  `(ℓ − 1)ᴺ` λ-ideals, line-generated `ψ`, morphisms from lines, and fixed λ-subrings of a
  λ-involution. They are candidates for promotion. Taken: §8.17, `TauTrack/LambdaRing/Lines.lean`,
  STRUCTURES 1.64.

### 8.13 The Witt reading, `H² = λ²(H¹ ⊕ H¹)`, and descent by root-squaring (5 Dec 2026)

The owner asked for P1–P3 of §8.12 on 5 Dec 2026, in an order of our choosing: P1 first, since it
is the tool, then P2 and P3 together.

**Scan (5 Dec 2026, listed).**
- TauCeti `RingTheory/WittVector/` (listed): `Big/` has the big Witt ring by coordinates with its
  ghost map (`BigWittVector`, `ghostMap`, `mk'`, `map`). grep `PowerSeries` in `Big/`: no hits, so
  there is no series model and no map from λ-rings. `LambdaRing/MonoidAlgebra.lean`:
  `lineMonomial`, `lineMonomial_lambda_single`, `lineMonomialMapDomain`.
- Corpus: `CauchyDirichlet/Witt.lean` (`wittSeries`, `theta_wittSeries`, `wittSeries_add`,
  `wittSeries_injective`, `teichmuller`, `versch`, `heckePoly_eq_wittSeries`); grep
  `surject|exists` there: no hits, so no surjectivity. `CauchyDirichlet/Bell.lean`,
  `LogDerivation.lean` (`bell_valDerivation`). S62: `h2Fun`, `h2TwFun`, `h2CharPoly_eq_prod`,
  `bell_h2Fun_mul_h2CharPoly`, `LH2Gauss_mul_eq`.
- PaperLib `RingTheory/WittVector/LambdaRing/` (four files read): `SpecialLambdaRing.lean` has
  `oppositeSeries : R →+ W(R)` with ghost components the Adams operations
  (`ghostComponent_oppositeSeries`) and lines going to Teichmüller vectors; `BigWittVector.lean`
  defines `W(A)` as `1 + tA⟦t⟧`. Both sit on PaperLib's own `PreLambdaRing` class. No megatheorem
  and no `sorry` in these files. P1 below is the same map on TauCeti's structure and the corpus's
  coordinates, so that it meets the Bell series; PaperLib is credited in the file header.

**Lean: `S73/LambdaWitt.lean` (P1)** (standard axioms, no `sorry`).
- *Every series with constant term `1` is a Witt vector.* The coordinates come one at a time,
  `x_{n+1} = [X^{n+1}]∏_{k ≤ n}(1 − x_kXᵏ) − F_{n+1}` (`wittCoord_succ`). So
  `wittSeries_ofSeries`, `ofSeries_wittSeries`, and
  `oneSeriesEquiv : Multiplicative W(R) ≃* oneSeries R`.
- *`σ = toWitt Λ : R →+ W(R)`* with `E(σz) = λ_{−X}(z)` (`wittSeries_toWitt`). A line goes to its
  Teichmüller vector (`toWitt_of_isLine`), so `σ(a + b) = [a] + [b]` for lines
  (`toWitt_add_of_isLine`), the Witt vector of the Hecke polynomial.
- *Ghost = Adams*: `ghostSeries_toWitt`, `ghostMap_toWitt`, `w_n(σz) = ψⁿz`. The corpus gives
  `θE = −(ghost)·E`, TauCeti gives `θλ_{−X} = −ψ_X·λ_{−X}`, and `λ_{−X}` is a unit.
- *Naturality*: `map_toWitt`.
- *Bell series*: `bell_logDeriv_eq`. If `Bell_p f = 1/E`, `θE = −ψE` and `g ⋆ f = 1`, then
  `Bell_p(g ⋆ D_{v_p} f) = ψ`. Readings:
  - λ-ring: `logDeriv_apply_prime_pow`, `(f⁻¹ ⋆ D_{v_p} f)(pⁿ) = ε(ψⁿz)`;
  - Witt: `bell_logDeriv_witt`, the ghost series;
  - Hecke: `logDeriv_heckePoly`, `αⁿ + βⁿ`;
  - ζ: `logDeriv_zeta`, `(μ ⋆ D_{v_p}ζ)(pⁿ) = 1`, von Mangoldt's `Λ(pⁿ) = log p`.

**Lean: `S73/LambdaH2.lean` (P2, P3)** (standard axioms, no `sorry`).
- *Hodge numbers*: `lambda_hodge`, `λᵏ(n([a] + [b])) = Σ_{i+j=k} C(n,i)C(n,j)[aⁱbʲ]`;
  `lambda_two_E`, `λ²([a] + [b]) = [ab]`; `H2_eq`, `λ²(2([a] + [b])) = [a²] + [b²] + 4[ab]`.
- *Euler factor*: `eulerFactor z = ε(λ_{−X}z)` with `ε : ℤ[S] → S`, `[s] ↦ s`.
  `eulerFactor_H2_eq_h2CharPoly`: it is S62's Künneth polynomial. `ev_adams_H2`: the traces
  `α²ⁿ + β²ⁿ + 4(αβ)ⁿ`.
- *Against `h2Fun`*: `bell_h2Fun_mul_eulerFactor` at every odd `p`, with `α + β = a_p(E)` and
  `αβ = p` (witness `exists_add_mul_eq`).
- *Extension principle*: `eq_of_eq_on_of`. Two families of Euler factors that turn sums into
  products agree on `ℤ[S]` once they agree on each `[s]`; proof through `ofSeries`, since both
  become additive maps to `W(S)`.
- *Descent*: `teichmuller_add_teichmuller_neg`, `[a] + [−a] = V₂[a²]`; `graeffe`,
  `E(z)·E([−1]z) = V₂E(ψ²z)`; `eulerFactor_twist`, the twist by `[−1]` is `X ↦ −X`;
  `bell_h2_split` and `bell_h2_inert` for `h2Fun · h2TwFun`.
- *Swap*: `H2_comm`; `lineMonomialMapDomain_H2`, a map of eigenvalues is a λ-ring map (TauCeti's
  `lineMonomialMapDomain`); `conj_H2`, complex conjugation fixes `H²(π, π̄)`.

**Reading.**
- *P1.* A pre-λ structure is an additive map to `W`; its ghost components are the Adams
  operations. On the Dirichlet side the ghost series is the logarithmic derivative of the Euler
  factor, `f⁻¹ ⋆ D_{v_p} f`, whose value at `pⁿ` is the trace of `Frobⁿ`. `Λ = μ ⋆ D_log ζ`
  (DICTIONARY §14) is the case `z = [1]`. The Bell hub's `E(x)` (S57) and TauCeti's λ-rings meet
  at `σ`.
- *P2.* The factorisation of `L(H²)` is a λ-ring identity: `H² = λ²(H¹ ⊕ H¹)`, and the four Tate
  lines are the coefficient `C(2,1)² = 4` of `[ab]`. In `λ^{2i}(n(φ + φ̄))` the line `(φφ̄)ⁱ = Nⁱ`
  has multiplicity `C(n,i)²`. For `E = E_i` these are the Galois-invariant classes over `ℚ(i)` in
  `H^{2i}(Eⁿ)`, because `φᵃφ̄ᵇ = Nⁱ` forces `a = b = i`.
- *P3.* Descent from `ℚ(i)` to `ℚ` is the local Artin formalism. At a split prime there are two
  copies with swapped parameters (`H2_comm`, `conj_H2`). At an inert prime the product of the
  factor and its twist is `V₂` of the `Frob²`-factor (`graeffe`), and `V₂` is induction from
  residue degree `2` (`wittSeries_versch`). The Witt form is `x + [−1]x = V₂F₂x`, here on
  Teichmüller sums. The global identity is S62's `(1 − 2^{1−s})·LH2Gauss = LH2·LH2tw`. At `2`,
  three Tate classes are unramified over `ℚ` (`bell_h2Fun_two`) and four over `ℚ(i)`.
- *§8.12's conjugation.* `L ↦ L⁻¹` on `K(ℂP^{2n+1})` is the unitary form of `π ↦ π̄ = pπ⁻¹`; both
  are λ-ring maps, and the invariants are the descended objects.
- *Classical.* Grothendieck (1958) and Atiyah–Tall (1969) for `λ → W` with ghost `= ψ`;
  Cartier/Witt for `W ≅ 1 + tA⟦t⟧`; Graeffe's root-squaring (Dandelin 1826, Lobachevsky 1834,
  Graeffe 1837) `[memory]`; Artin's induction formalism (1923, 1930) `[memory]`; Hodge numbers of abelian varieties as
  an exterior algebra `[memory]`.

**Not done.**
- The `ℚ(i)` arithmetic function `(idA ⋆ chiIdA)⁴ ⋆ c²` and its `LSeries = LH2Gauss`. Note
  `h2Fun ⋆ h2TwFun ⋆ idA = (idA ⋆ chiIdA)⁴ ⋆ c² ⋆ chi0IdA` is ring algebra from `h2TwFun_eq`.
- λ-ring axioms for products, which would make `σ` a ring map (on `ℤ[S]`: §8.14, `sigma`).
- `x + [−1]x = V₂F₂x` for every `x ∈ W` (needs the Frobenius `F₂`).
- Inertia at `2` in λ-terms (`λ²(V)^I = 3[2]` over `ℚ`, `4[2]` over `ℚ(i)`): stated by S62, not
  derived.

**Next (proposal, not agreed).** P4 (parity), P5 (ζ-values) and Home from §8.12 remain. A new
option: genus two. `λ²` of the four Frobenius lines of an abelian surface splits off the
polarisation line, leaving the five-dimensional piece of `Sp(4) ≅ Spin(3, 2)`, the "genus two is
orthogonal" key fact, as a λ-ring identity.

### 8.14 Genus two through `λ²`: `Sp(4)` against `SO(5)` in the line-monomial λ-ring (5 Dec 2026)

The owner chose the genus-two option of §8.13 on 5 Dec 2026.

**Scan (5 Dec 2026, listed).**
- TauCeti `RingTheory/LambdaRing/` (listed: `Adams`, `Basic`, `Binomial`, `Gamma`,
  `LocallyConstant`, `MonoidAlgebra`): `lambda_add`, `lambda_add_eq_add_sum`, `IsLine`,
  `IsLine.lambda_eq_zero`, `IsLine.totalSeries_eq`, `coeff_totalSeries`. No lemma for `λ²(x + y)`
  and nothing on `Sp(4)`, `GSp(4)` or exterior squares (grep `exterior|lambda 2`). Octo, "second
  lambda operation of a sum": no relevant hit.
- Corpus: grep `GSp4|Sp4|wedge2|exterior2` over `tau-track/` and `docs/` finds only
  `S41/SymplecticOrthogonal.lean` (`wedge2`, `pI`, `pJ`, `J4`, `omega`, `IsSp`, `pf_act`,
  `perpBasis`) and its docs. `S69/LocalRankin.lean`: `satake_product`. Hub is not read or imported.
- PaperLib `NumberTheory/Automorphic/ExteriorStdPol4.lean` (read; no `sorry`, no axiom): the
  matrix version on a field, `GSp4SatakeParam`, `similitudeChar`, `exterior2DiagMatrix`,
  `standardEulerPoly`, `twistedExterior2Poly_eq_mul_standardEulerPoly`,
  `boecherer_schmidt_standard_poly_eq`, `yoshida_standard_poly_factorization`,
  `rankinSelbergPoly2`, `saitoKurokawaSatake`. Credited in the file header; the λ-ring and Witt
  route below is ours.

**Lean: `S73/GenusTwoLambda.lean`** (standard axioms, no `sorry`). `V = V₁ + V₂`,
`V₁ = [a] + [a′]`, `V₂ = [b] + [b′]` with `aa′ = bb′ = q` (`spinor`); `W = [q] + V₁V₂`
(`standard`).
- *λ of a sum*: `lambda_two_add`, `λ²(x + y) = λ²x + xy + λ²y`, in any pre-λ-ring;
  `lambda_succ_add_of_isLine`, `λᵏ⁺¹(l + y) = λᵏ⁺¹y + l·λᵏy`.
- *The 4*: `lambda_two_spinor`, **`λ²V = [q] + W`**; `lambda_three_spinor`, `λ³V = [q]V`;
  `lambda_four_spinor`, `λ⁴V = [q²]`; `lambda_spinor_of_five_le`, `λᵏV = 0` for `k ≥ 5`.
- *The 5*: `lambda_two_standard`, **`λ²W = [q](V² − λ²V)`**; `standard_eq_spinor`, the four
  eigenvalues `ab, a′b′, ab′, a′b` of `V₁V₂` pair off with products `q²`; so
  `lambda_four_standard`, `λ⁴W = [q³]W`; `lambda_five_standard`, `λ⁵W = [q⁵]`;
  `lambda_standard_of_six_le`.
- *Euler factors*: `eulerFactor_spinor_eq`, `1 − a₁X + a₂X² − qa₁X³ + q²X⁴`;
  `eulerFactor_standard_eq`, **`(1 − qX)(1 − (a₂ − 2q)X + (q(a₁² − 2a₂) + 2q²)X² − q²(a₂ − 2q)X³
  + q⁴X⁴)`**; `eulerFactor_lambda_two_spinor`, `eulerFactor_lambda_two_spinor_eq`.
- *Witt product*: `teichmuller_one`, `teichmullerHom`, **`sigma : ℤ[S] →+* W(S)`**,
  `wittSeries_sigma`; `sigma_eq_map_toWitt`, `σ = ε ∘ λ_t`; `map_toWitt_mul`; `eulerFactor_mul`,
  the Euler factor of a product is the Witt product; `eulerFactor_pair_mul` (through
  `wittSeries_rankinSelberg`) and `eulerFactor_pair_mul_eq` (S69's `satake_product`).
- *Lifts*: `eulerFactor_of_mul`, a line twist rescales `X`; `eulerFactor_standard_sk`
  (Saito–Kurokawa); `eulerFactor_standard_eq_mul` (Yoshida); `H2_eq_genus_two` (P2 is
  `V₁ = V₂`).
- *Plücker (S41)*: `wedge2_diagonal`; `sum_of_wedge2_diagonal`, the eigenvalue class of `Λ²g` is
  `λ²` of that of `g`; `trace_wedge2_diagonal`; `transpose_mul_J4_mul_diagonal`, `diag(d)` has
  `dᵀJ₄d = qJ₄` iff `d₀d₂ = d₁d₃ = q`, the witness that the hypotheses describe the torus of
  `GSp(4)`; `wedge2_diagonal_mulVec_omega`, `Λ²g ω = qω`.

**Reading.**
- *Genus two is orthogonal* (key fact), as λ-ring identities. The 4 of `Sp(4)` is the spinor of
  `Spin(3, 2)`; `λ²` of it is the polarisation line `[q]`, which is S41's `ω`, plus the vector
  representation `W` of `SO(3, 2)`. `λ³V = [q]V` is `V ≅ V^∨ ⊗ ν` (symplectic), `λ⁴W = [q³]W`
  is `W ≅ W^∨ ⊗ ν²` (orthogonal), and the determinants are `ν²` and `ν⁵`.
- *`B₂ = C₂`.* `λ²W = ν·Sym²V`: the adjoint of `so(5)` is the adjoint of `sp(4)`, ten
  eigenvalues on each side.
- *L-functions.* Andrianov's spinor factor is `E(V)`; the standard factor `E(W)` is a polynomial
  in its coefficients `a₁, a₂, q` (classical, the formula PaperLib attributes to
  Böcherer–Schmidt). For a Saito–Kurokawa lift of `f`, `V₁ = [p^{k−1}] + [p^{k−2}]` and
  `E(W) = (1 − qX)L_p(f, p^{k−1}X)L_p(f, p^{k−2}X)`; for a Yoshida lift `E(W) = (1 − qX)RS(f × g)`.
  These are in the arithmetic normalisation; divide the eigenvalues by `q` for the unitary one.
- *Witt.* On `ℤ[S]`, `σ = ε ∘ λ_t` is a ring map: the λ-ring axiom `λ_t(xy) = λ_t(x) ⋆ λ_t(y)`
  after evaluation, and the reason Rankin–Selberg is a Witt product (S57's
  `wittSeries_rankinSelberg`). This settles §8.13's "λ-ring axioms for products" for the
  line-monomial λ-ring.
- *`E × E′`.* `H² = λ²(H¹(E) ⊕ H¹(E′)) = 2[p] + V₁V₂`: two Tate lines and the Rankin–Selberg
  factor. For `E_i × E_ρ` this is the NS rank 2 and S69's `L(P)`; for `E × E` (P2) the 5 is
  `[ab] + ([a] + [b])²`.
- *Classical.* `Λ²(4) = 1 ⊕ 5` and `B₂ = C₂` (É. Cartan) `[memory]`; Andrianov's spinor
  L-function (1974) `[memory]`; the L-functions of Saito–Kurokawa lifts (Andrianov, Maass, Zagier,
  1979–81) and of Yoshida lifts (Yoshida 1980) `[memory]`; Teichmüller multiplicativity and
  `W ≅ 1 + tA⟦t⟧` (Witt, Cartier).

**Not done.**
- `σ` a ring map for a general λ-ring (only `ℤ[S]`, through Teichmüller vectors).
- Symplectic against orthogonal is not visible in eigenvalue classes alone (both pair
  eigenvalues to the multiplier); S41's forms carry it. Only the diagonal torus is bridged, not
  `Λ²g` for a general similitude `g` (done in §8.15).
- No Siegel eigenform's Hecke eigenvalues are fed in: S66's `χ₁₀` is a Saito–Kurokawa lift, but
  Hub is not imported.

**Next (proposal, not agreed).**
- `Λ²g ω = ν(g)ω` for every similitude (`gᵀJ₄g = νJ₄`), extending S41's `act_omega`, so the
  split `[q] + W` holds off the torus. Taken: §8.15.
- With the owner's leave to import Hub, `eulerFactor_standard_sk` at `χ₁₀`.
- P4 (parity), P5 (ζ-values) and Home from §8.12.

### 8.15 Genus two off the torus: `Λ²g = [ν] + W` for every similitude (5 Dec 2026)

The owner chose "split off the torus" from §8.14's Next on 5 Dec 2026.

**Scan.** S41 `SymplecticOrthogonal.lean` (read): `mul_J4_mul_transpose`, `act_omega`,
`det_eq_one_of_isSp`, `pf_act_of_isSp`, `pfPair_act_of_isSp`, `pfPair_act_omega`, all for
`ν = 1`, through `mul_eq_one_comm`. Mathlib: `mul_adjugate`, `det_succ_row`,
`charpoly_mul_comm`, `charpoly_diagonal`, `Monic.isRegular`,
`mul_right_mem_nonZeroDivisors_eq_zero_iff`.

**Lean: `S73/GenusTwoSplit.lean`** (standard axioms, no `sorry`). `IsGSp g ν` is `gᵀJ₄g = νJ₄`;
`ν` is a non-zero-divisor where stated.
- *Determinant*: `det_eq_sq_of_isGSp`, `det g = ν²`, from `Pf(gᵀJ₄g) = det g · Pf(J₄)`, with no
  hypothesis on `ν`.
- *Transpose*: `mul_J4_mul_transpose_of_isGSp`, `IsGSp.transpose`, `gJ₄gᵀ = νJ₄`. With
  `B = −J₄gᵀJ₄`, `Bg = ν`; then `(gB − ν)g = 0`, multiply by the adjugate, and cancel
  `det g = ν²`.
- *The line*: `act_omega_of_isGSp`, `wedge2_mulVec_omega_of_isGSp`, **`Λ²g ω = νω`**.
- *The form*: `pf_act_of_isGSp`, `pfPair_act_of_isGSp`, `Pf(Λ²g a) = ν²Pf(a)`.
- *The quotient*: `pfPair_act_omega_of_isGSp`, `Pf(Λ²g a, ω) = νPf(a, ω)`;
  `act_mem_perp_of_isGSp`, `ω^⊥` is stable.
- *Characteristic polynomial*: `adapted`, `adaptedInv` (unimodular; columns `e₀, e₂, e₃, e₅,
  e₁ − e₄` spanning `ω^⊥`, then `e₁`); `wedge2Perp g`, `Λ²g` on `ω^⊥`; `wedge2Adapted_last`, the
  last row in that basis is `(0, …, 0, ν)`; **`charpoly_wedge2_of_isGSp`,
  `χ(Λ²g) = (X − ν)χ(W)`**, over any commutative ring.
- *Torus*: `charpoly_wedge2Perp_diagonal`, `χ(W)` has the roots `q, d₀d₁, d₀d₃, d₁d₂, d₂d₃`.
- *Witness*: `isGSp_parabolic`, `[[1, S], [0, ν]]` with `S` symmetric is a similitude of
  multiplier `ν`, not diagonal; an `example` checks `Λ²g ω = 2ω` over `ℤ` for one of them.

**Reading.**
- The split `λ²V = [q] + W` of §8.14 holds for every symplectic similitude, not only on the torus:
  `ω` spans the line `[ν]`, `ω^⊥` carries the 5, and the 5 is an orthogonal similitude of
  `(ω^⊥, Pf)` with multiplier `ν²`. This is `GSp(4) → GO(3, 2)`, the "genus two is orthogonal"
  key fact for the whole group.
- Over `ℤ`, with `ν = p` the multiplier of a Frobenius, the split is a filtration
  `0 → ω^⊥ → Λ² → ℤ(ν) → 0`. The characteristic polynomial still factors, but `ω` maps to
  `Pf(ω, ω) = −2` in the quotient, so `Λ² = ℤω ⊕ ω^⊥` holds only after inverting `2`. This is the
  same `2` as in `eq_sum_perpBasis`.
- *Classical.* `Λ²(4) = 1 ⊕ 5` for `GSp(4)` and `GSp(4) → GO(5)` (É. Cartan) `[memory]`; the
  Pfaffian identity `det g = ν²` for similitudes `[memory]`.

**Not done.**
- The general fact that `χ(Λ²g)` is `λ²` of `χ(g)` for every `g` (here the torus and the
  factor `X − ν`).
- The spin double cover `GSpin(3, 2) → GSO(3, 2)`.

**Next (proposal, not agreed).**
- With the owner's leave to import Hub, `eulerFactor_standard_sk` at `χ₁₀`.
- P4 (parity), P5 (ζ-values) and Home from §8.12.

### 8.16 The parity in the λ-ring: `(−1)^F` as the twist by `[−1]` (P4, 6 Dec 2026)

The owner chose P4 on 5 Dec 2026. §8.12 proposed recording `σ = (−1)ᵃ` on the associated graded as
a parity instance next to S49; it is now in Lean, with the genus-two half-spin modules.

**Scan (5–6 Dec 2026, listed).** grep `supertrace|superTrace|λ₋₁|lambda_{-1}` over TauCeti,
Mathlib and `tau-track/`: one TauCeti hit (`RepresentationTheory/Quiver/Zigzag/.../Trace.lean`,
a degree-two supertrace on DG quiver objects, unrelated). PaperLib code search
(`supertrace`, `Lefschetz`): no hits. TauCeti `LambdaRing/Basic.lean`: `totalSeries_sum`,
`totalSeries_zero`, `IsLine.totalSeries_eq`. Corpus: `ProjectiveK`'s
`IsLineGenerating.totalSeries_mul` (`λ_t(ℓz) = λ_{ℓt}(z)`), `ComplexProjectiveK`'s
`isLineGenerating_lineMonomial`, `QuaternionicK`'s `conj_x`, `v`, `basisP`.

**Lean: `S73/ParityLambda.lean`** (standard axioms, no `sorry`).
- *Lines*: `totalSeries_sum_lines`, `λ_t(Σℓᵢ) = ∏(1 + ℓᵢt)`; `lambda_sum_lines_eq_zero`, rank;
  **`sum_pow_mul_lambda_sum_lines`, `Σ_k cᵏλᵏ(Σℓᵢ) = ∏(1 + cℓᵢ)`**: the supertrace at `c = −1`,
  the trace at `c = 1`, in any pre-λ-ring.
- *Parity = twist*: `lambda_of_mul`, `λᵏ([r]z) = [rᵏ]λᵏz`; **`lambda_neg_one_mul`,
  `λᵏ([−1]z) = [(−1)ᵏ]λᵏz`**; `ev_lambda_neg_one_mul`.
- *Genus one*: `str_E`, `1 − V + λ²V = (1 − [α])(1 − [β])`; `ev_str_E`, `1 − a_p + p`;
  `ev_str_E_twist`, the quadratic twist `1 + a_p + p`.
- *Genus two*: `evenPart`, `oddPart`; **`evenPart_spinor`, `Λ^{even} = (1 + [q] + [q²]) + W`**;
  **`oddPart_spinor`, `Λ^{odd} = (1 + [q])V`**; `evenPart_sub_oddPart`, `evenPart_add_oddPart`,
  `∏(1 ∓ [ℓ])`; `ev_evenPart_sub_oddPart`, `1 − a₁ + a₂ − qa₁ + q²`; `evenPart_neg_one_mul`,
  `oddPart_neg_one_mul`, the twist fixes the even part and negates the odd part.
- *`K(ℂPᵐ)`*: `x_dvd_conj_sub`, `conj c ≡ c (mod x)`; `conj_x_pow`; **`conj_x_pow_mul`,
  `conj(xᵃc) ≡ (−1)ᵃxᵃc (mod x^{a+1})`**.

**Reading.**
- *One sign, three places.* S49's `(−1)^F` on `H*(A) = ΛH¹` is the λ-ring twist by the sign
  line; P3's `X ↦ −X` (`eulerFactor_twist`) is the same twist seen in the Euler factor; and on
  `K(ℂPᵐ)` complex conjugation acts on `gr^a = xᵃ/x^{a+1}` (that is, on `H^{2a}`) by `(−1)ᵃ`,
  with invariants `K(ℍPⁿ)` (§8.12).
- *Supertrace = Lefschetz.* `ε(λ₋₁V) = ∏(1 − ℓᵢ) = det(1 − F | H¹)`, which is
  `Σ(−1)ⁱtr(F | Hⁱ)`, the Lefschetz number: `#E(𝔽_p) = 1 − a_p + p`, and for an abelian surface
  the spinor Euler factor at `X = 1`. Twisting by `[−1]` turns the supertrace into the trace: the
  quadratic twist counts `1 + a_p + p`.
- *The two half-spin modules of an abelian surface.* `Λ^{even} = (1 + [q] + [q²]) + W` and
  `Λ^{odd} = (1 + [q])V`, each of rank 8. This is the Lefschetz decomposition: `1, ω, ω²` span the
  3 of the Lefschetz `sl₂`, `W` is the primitive part of `H²` (the 5 of §8.14–§8.15), and
  `H¹ ⊕ H³ = V ⊗ 2`. Under `Spin(5) × SL(2)` the even half is `(5, 1) + (1, 3)` and the odd
  half `(4, 2)`.
- *Classical.* The Lefschetz trace formula and `#A(𝔽_q) = det(1 − F | H¹)` (Weil) `[memory]`; the
  Lefschetz decomposition `[memory]`; conjugation acting by `(−1)ᵃ` on `H^{2a}(ℂPᵐ)` `[memory]`;
  `H^{even}` of an abelian surface with the Mukai pairing, and `Spin(H¹ ⊕ H¹^∨)` acting on `H*`
  with the two parities as half-spin modules (Mukai; Golyshev–Lunts–Orlov) `[memory]`.

**Not done** (all three done in §8.17).
- Ranks of `Λ^{even}`, `Λ^{odd}` (8 each) as an augmentation statement.
- The Mukai pairing on `Λ^{even}` and the `Spin(4, 4)` action.
- `ε(λ₋₁z)` as the Euler factor at `X = 1` for every finite-rank `z` (here genus one and two).

**Next (proposal, not agreed).** P5 (ζ-values), Home (§8.12); with the owner's leave to import
Hub, `eulerFactor_standard_sk` at `χ₁₀`.

### 8.17 ζ-values, a home for the λ-ring lemmas, and the half-spin points (6 Dec 2026)

The owner asked on 6 Dec 2026 for P5 (the ζ-value bridge), Home (the reusable λ-ring file) and
the three Not-done points of §8.16.

**Scan (6 Dec 2026, listed).**
- Mathlib: `riemannZeta_zero`, `riemannZeta_neg_nat_eq_bernoulli`, `riemannZeta_neg_three`,
  `riemannZeta_neg_five` (`LSeries/HurwitzZetaValues.lean`; no `ζ(−1)` or `ζ(−7)` lemma there);
  `EisensteinSeries.E_qExpansion_coeff`, coefficient `−(2k/B_k)σ_{k−1}(n)`;
  `E₄_qExpansion_coeff_one` (`LevelOne/DimensionFormula.lean`).
- TauCeti: `bernoulli_eight` (`NumberTheory/Bernoulli/Values.lean`);
  `representationNumber_typeE₈RootLattice_two_mul`, `r_{E₈}(2m) = 240σ₃(m)`, from `Θ_{E₈} = E₄`
  (`ModularForms/ThetaSeries/E8.lean`). octo: no E₈ root count in Mathlib (Cartan matrices only).
- TauCeti `RingTheory/LambdaRing/` (listed: `Adams`, `Basic`, `Binomial`, `Gamma`,
  `LocallyConstant`, `MonoidAlgebra`): `ofClosure`, `IsLambdaSubring`, `lineMonomialMapDomain`
  (into `ℤ[N]` only), `binomial`. No line-generated notion, no λ-map from lines into a general
  λ-ring, no equaliser λ-subring (grep `eqLocus`: no hits).
- Corpus: importers of `ComplexProjectiveK`, `ProjectiveK`, `QuaternionicK`, `GenusTwoLambda`,
  `ParityLambda` are S73 files only, so the generic lemmas could move without touching other
  sessions. S41 has `pf_act` but no polar `pfPair_act` (only under `IsSp`).

**P5: `S73/ZetaBridge.lean`.**
- `m_one_mul_zeta`, `m_two_mul_zeta`, `m_four_mul_zeta`: **`m(1)ζ(0) = −1`, `m(2)ζ(−1) = −1`,
  `m(4)ζ(−3) = 2`**, so `m(1) = −1/ζ(0)`, `m(2) = −1/ζ(−1)`, `m(4) = 2/ζ(−3)`
  (`m_one_eq`, `m_two_eq`, `m_four_eq`); also `m(4)ζ(−7) = 1`. `zeta_neg_one`, `zeta_neg_seven`
  from `B₂ = 1/6`, `B₈ = −1/30`.
- `zeta_one_sub_of_even`, `ζ(1 − k) = −B_k/k`; **`E_coeff_eq_two_div_zeta`: the `qⁿ`-coefficient
  of `E_k` is `(2/ζ(1 − k))σ_{k−1}(n)`** for even `k ≥ 4`, `n ≥ 1`. In Lean `x/0 = 0`, so the
  identity needs no `B_k ≠ 0`.
- `m_four_eq_E₄_coeff_one`: `m(4)` is the `q`-coefficient of `E₄`; `m_four_eq_roots_E₈`:
  **`m(4) = r_{E₈}(2) = 240`**, the roots of `E₈`, through TauCeti's `Θ_{E₈} = E₄`.
- `m(3) = 56` is not of this form, and §8.9 shows `1/56` is not attained: the `ζ`-reading is
  special to Hopf invariant one.

**Home: `TauTrack/LambdaRing/Lines.lean`** (namespace `TauTrack.LambdaRing`).
- Moved from S73: `IsLineGenerating` with `adams_adams`, `adams_mul`, `adamsRingHom`,
  `isLineGenerating_lineMonomial` (from `ComplexProjectiveK`); `totalSeries_mul`, `isLine_inv`,
  `isLambdaIdeal_span_mul`, `isLambdaIdeal_span_pow`, `IsLineGenerating.quotient` (from
  `ProjectiveK`); the sums of lines (from `ParityLambda`); `lambda_two_add`,
  `lambda_succ_add_of_isLine` (from `GenusTwoLambda`). The S73 files import it; names are
  unchanged except for the namespace.
- New: `IsLineGenerating.lambda_mul`, `λᵏ(ℓz) = ℓᵏλᵏz`; **`IsLineGenerating.lambdaHom`: a ring
  map sending the generating lines to lines is a λ-map**, with `hom_ext`; **`liftLines`: a monoid
  map `M → R′` into lines extends to a λ-map `ℤ[M] → R′`**; **`isLambdaSubring_eqLocus`: the
  equaliser of two λ-maps is a λ-subring**, so `fixedSubring σ` is, and for an involution the
  trace `z + σz` and norm `z·σz` are fixed.
- `QuaternionicK.isLambdaSubring_fixedConj` is now one line from `isLambdaSubring_fixedSubring`;
  `ParityLambda.lambda_of_mul` one line from `lambda_mul`.

**Half-spin ranks and the Euler factor at `X = 1`: `S73/HalfSpin.lean`.**
- `rank : ℤ[S] → ℤ`, `[s] ↦ 1`, is `liftLines` into the binomial structure, so
  `rank(λᵏz) = C(rank z, k)`. **`rank_evenPart_spinor`, `rank_oddPart_spinor`: both halves have
  rank 8.** `rank_supertrace`, `rank_trace`: ranks `0` and `2ⁿ`, so each half has `2ⁿ⁻¹`.
- `coeff_eulerFactor`: the `Xᵏ`-coefficient is `(−1)ᵏε(λᵏz)`. For `z` of λ-dimension `≤ n`
  (`LambdaDimLE`, witnessed by sums of lines) the Euler factor is a polynomial
  (`eulerFactor_eq_trunc`), and **`eval_one_eulerFactor`: its value at `X = 1` is `ε(λ₋₁z)`**.
  For lines, `∏(1 − ℓᵢ)`; for genus two, `(1 − a)(1 − a′)(1 − b)(1 − b′)`.

**The Mukai pairing: `S73/MukaiPairing.lean`.**
- `EvenForms R = R × Λ²R⁴ × R`, `mukai (r, a, s) (r′, a′, s′) = a ∧ a′ − rs′ − sr′`: symmetric,
  even (`⟨x, x⟩ = 2(Pf a − rs)`).
- `pfPair_act`, `(Λ²g a) ∧ (Λ²g b) = det g (a ∧ b)`; **`mukai_actEven`: `GL₄` acts by
  similitudes with multiplier `det g`**, `SL₄` by isometries.
- **`bField` and `betaField` are isometries** (`mukai_bField`, `mukai_betaField`), additive in
  `B` (`bField_add`, `betaField_add`); `bField B` is the wedge product with `e^B = (1, B, Pf B)`
  (`bField_eq_mulEven`, `expB_add`), and `e^B` is null (`mukai_expB_self`).
- **`hypE`, `hypF`, `mukai_hypE_hypF`, `eq_sum_hyp`: a hyperbolic basis, so the lattice is `U⁴`**,
  even unimodular of signature `(4, 4)`.

**Reading.**
- *Hopf invariant one and ζ.* The three groups `ℤ/2, ℤ/12, ℤ/240` of §8.9 are read from `ζ` at
  `0, −1, −3`. The last, `240 = 2/ζ(−3)`, is the `E₄` coefficient and the root count of `E₈`: the
  octonionic Hopf map, the Eisenstein table (S55) and the `E₈` base meet at one number.
- *Twisting in three guises.* `λ_t(ℓz) = λ_{ℓt}(z)` in K-theory (§8.11), the sign line as
  `(−1)^F` (§8.16), and the B-field `e^B ∧` on `Λ^{even}`: tensoring the Mukai vector by a line
  bundle multiplies by `ch(L) = e^{c₁(L)}`.
- *The half-spin module of genus two.* `Λ^{even}V` has rank 8 and carries the Mukai form `U⁴`;
  `gl₄ ⊕ Λ² ⊕ Λ²^∨` (dimension `16 + 6 + 6 = 28`) acts infinitesimally, the Lie algebra of
  `Spin(4, 4)`.

**Links that reached classical results.**
- `ζ(1 − k) = −B_k/k` (Euler) and the Eisenstein coefficients `−(2k/B_k)σ_{k−1}(n)`; `Θ_{E₈} = E₄`
  (Hecke, Witt; Serre VII §6); Adams' image of `J`: orders `24` and `240` in `π₃ˢ` and `π₇ˢ`,
  denominators of `B₂ₛ/4s`, with `m(2) = 12` the complex e-invariant `[memory]`.
- Mukai (1987): `H^{even}(A, ℤ)` of an abelian surface with the Mukai pairing is `U⁴`, and
  `e^{c₁(L)}` acts isometrically `[memory]`. Chevalley's spinor pairing on `Λ^{even}`, B-fields
  in generalized geometry (Hitchin 2003, Gualtieri 2004) `[memory]`.
- The augmentation of a λ-ring is a λ-map to the binomial structure, and `Λ^•` of rank `n` has
  Euler characteristic `0` (classical).

**Not done.**
- That `actEven`, `bField`, `betaField` generate `Spin(4, 4)`, and the double cover itself.
- `χ(Λ²g) = λ²χ(g)` for a general `g` (§8.15).
- `eulerFactor_standard_sk` at `χ₁₀` (needs the owner's leave to import Hub).

**Next (proposal, not agreed).** Promote `TauTrack/LambdaRing/Lines.lean` (GOAL-PROMOTION:
re-derived and reusable); the Mukai pairing on the Néron–Severi part (`H^{1,1} ∩ H²(A, ℤ)` with
`e^{NS}`) for `E_i × E_i`, where the four curves give `NS` of rank 4. The second was taken on
6 Dec 2026: §8.18.

### 8.18 `NS(E_i × E_i)` as Hermitian matrices; its Mukai lattice; polarisations (6 Dec 2026)

The owner chose on 6 Dec 2026 the Mukai pairing on the Néron–Severi part of `E_i × E_i`.

**Scan (6 Dec 2026, listed).**
- Corpus: S42 `mem_hodgeClasses_omegaI` (Hodge classes at `Z = i·1₂`: `x₁₂ = x₃₄`, `x₁₄ = x₂₃`);
  S43 `Subtori.lean` (`classEx0`, `class0xE`, `classDiag`, `classGraphI`,
  `integralHodgeConjectureFor_EiEi`) and `ShiodaInose.lean` (`wedgeZ`, `tN₁`, `tN₂`,
  `omegaN_eq_T`); S47 `Intersections.lean` (`fourCurves_gram`, `reduced_mul_reduced`, in the real
  exterior algebra); S51 `ProductIntersection.lean` (`inter`, `inter_apply`, `gram_fourCurves`,
  `det_gram_fourCurves = −4`) and `ProductEndomorphisms.lean` (`conjClass`: `Γ_i ↦ Γ_{−i}`, fixed
  rank 3). Not in the corpus: the Hermitian form of `NS`, the action of `End(A) = M₂(ℤ[i])` on
  `Λ²` (grep `realif`: only S42's `Realification` of `ℝ ⊗ ℤ^{2n}`), a Mukai lattice of `E_i × E_i`
  (grep `Mukai`: only `MukaiPairing.lean`).
- Mathlib: `Zsqrtd.norm_eq_one_iff'`, `Zsqrtd.norm_eq_zero_iff`, `Zsqrtd.norm_nonneg`,
  `Matrix.det_fin_two_of`; octo: no determinant of the realification of a `ℤ[i]`-matrix (hits:
  `Complex.det_conjAe`, `Algebra.norm_complex_apply`), no Néron–Severi or Mukai lattice.
- TauCeti: grep `-i mukai|NeronSeveri|Néron` finds Néron models and line bundles
  (`Examples/AlgebraicGeometry/Neron/`, `AlgebraicGeometry/LineBundle/`), no Néron–Severi lattice
  of an abelian surface and no Mukai pairing; `Matrix.det_fin_four`.
- PaperLib (`gh search code`, 6 Dec 2026): `K3Surface/MukaiIsometry.lean` has the generic Mukai
  lattice `R × L × R` over TauCeti's `IntegralLattice`, with `mukaiExp`, `mukaiExpShift` (isometric
  shifts) and `mukaiDiagonalTwist`; `DerivedCategory/MukaiParity.lean` has Mukai vectors with
  `√td`. PaperLib is not a dependency of `tau-track`; our version is concrete, in S41's
  coordinates.

**`S73/HermitianNS.lean`: `NS(A) ≅ Herm₂(ℤ[i])`.**
- `toFin6`: S43's `Λ²ℤ⁴` in the complex-oriented basis `(e₁, e₃, e₂, e₄)` (`1, i` on each factor);
  **`pfPair_toFin6`: S41's wedge pairing is S51's intersection number**; `mem_hodgeClasses_iff`:
  Hodge iff `a₁₃ = a₂₄` and `a₁₄ + a₂₃ = 0`.
- `nsClass α β φ`, the class `α[E × 0] + β[0 × E] + D_φ` of `H = [[α, φ̄], [φ, β]]`;
  `eq_nsClass_of_isNS`: every Néron–Severi class is one. **`pf_nsClass`: `L²/2 = det H =
  αβ − N(φ)`**.
- `curveClass p q`: the curve `{(pz, qz)}` is the rank-one `v v*`, `v = (p, q)`;
  **`pfPair_curveClass`: `C · C′ = N(pq′ − qp′)`**. The four curves are `v = (1, 0), (0, 1),
  (1, 1), (1, i)`.
- `transOf`: `T(A) ≅ (ℤ[i], 2N)`, S43's `tN₁ 1, tN₂ 1` are `z = 1, −i`; `isNS_iff_orth`:
  `NS = T^⊥`; `two_smul_eq_nsClass_add_transOf` and `not_exists_nsClass_add_transOf`:
  `2Λ² ⊂ NS ⊕ T ≠ Λ²`.
- `realify`: `M₂(ℤ[i]) → M₄(ℤ)` is multiplicative with **`det(realify g) = N(det g)`**.
  **`act_realify_nsClass`: on `NS`, `H ↦ gHgᴴ`**; **`act_realify_transOf`: on `T`, multiplication
  by `det g`**; `act_realify_E0`: the image of `E × 0` is the curve of the first column, so the
  four curves are one orbit of `GL₂(ℤ[i])` (`orbit_class0xE`, `orbit_classDiag`,
  `orbit_classGraphI`).

**`S73/MukaiNS.lean`: the algebraic Mukai lattice.**
- `IsAlgMukai`, `isAlgMukai_iff`: **`Ñ(A) = H⁰ ⊕ NS ⊕ H⁴` is the orthogonal of `T(A)` in `U⁴`**.
  `mukai_mukaiVec`: `⟨v, v′⟩ = αβ′ + βα′ − 2Re(φφ̄′) − rs′ − sr′`; `algBasis_gram`:
  **`U ⊕ U ⊕ ⟨−2⟩²`**, `det_algBasis_gram`: discriminant `4`; `mukai_transVec_transVec`:
  `T ≅ ⟨2⟩²`.
- **`mukai_expB_expB`: `⟨e^B, e^C⟩ = −Pf(B − C)`** (Riemann–Roch); for curves
  `e^C = (1, C, 0)` and `mukai_expB_curveClass`: `⟨e^C, e^{C′}⟩ = C · C′ = N(pq′ − qp′)`;
  `fourCurves_expB_gram`: S51's Gram matrix.
- **B-fields and β-transforms from `NS` preserve `Ñ(A)` and fix `T(A)` pointwise**
  (`isAlgMukai_bField`, `bField_transVec`, `isAlgMukai_betaField`, `betaField_transVec`);
  `End(A)` preserves `Ñ(A)`, acts on `T(A)` by `det g` and scales the pairing by `N(det g)`
  (`actEven_realify_transVec`, `mukai_actEven_realify`); **`GL₂(ℤ[i])` acts by isometries**;
  the diagonal twist `(r, a, s) ↦ (s, −a, r)` is an involutive isometry, `−1` on `T(A)`.

**`S73/PrincipalPolarisation.lean`: one principal polarisation.**
- `shear_herm`, `swap_herm`: `(z, w) ↦ (z, tz + w)` moves `φ` to `φ + αt`; the swap exchanges
  `α, β`. `exists_norm_le`: some `t` gives `2N(φ + αt) ≤ α²`.
- **`exists_isUnit_herm_eq_one`: every positive definite binary Hermitian form over `ℤ[i]` of
  determinant `1` is `GL₂(ℤ[i])`-equivalent to the identity.** After the shear `αβ′ = 1 + N(φ′)
  ≤ 1 + α²/2`, so `β′ < α` unless `α = 1`; swap and descend.
- **`principal_polarisation`: a class with `L² = 2` and `L · [0 × E] > 0`
  (`pfPair_nsClass_class0xE`) is the image of `[E × 0] + [0 × E]` under an automorphism.**

**Reading.**
- *Minkowski space.* `Herm₂(ℂ)` with `det` is `ℝ^{1,3}`, and `H ↦ gHgᴴ` is `SL₂(ℂ) → SO⁺(1, 3)`
  `[memory]`. `NS(A)_ℝ` is this space: the Hodge index theorem is its signature `(1, 3)`, elliptic
  curves are null rays `v v*`, and their intersection is `N(det(v, v′))`. The ample classes modulo
  scaling form hyperbolic `3`-space, on which `Aut(A)` acts through the Picard group
  `PSL₂(ℤ[i])`; the four curves are four cusps, all in one orbit.
- *Two lattices from one det.* `NS` carries `det H` and `T` carries `N(z)`; `g` acts on the first
  by `H ↦ gHgᴴ` and on the second by `det g`. `det(gHgᴴ) = N(det g) det H`, so `GL₂(ℤ[i])`
  (`N(det g) = 1`) is an isometry of both.
- *Mukai vectors.* `v(L) = e^{c₁(L)}` (`td(A) = 1`) and `χ(F, G) = −⟨v(F), v(G)⟩`
  (Mukai `[memory]`), so `mukai_expB_expB` is Riemann–Roch. Line bundles, automorphisms and the
  twist are Hodge isometries of `H^{even}`, the kind that derived equivalences induce (Mukai,
  Orlov `[memory]`).
- *Genus two.* The product polarisation has reducible theta divisor `E × 0 + 0 × E`, and it is the
  only principal polarisation up to automorphism. Hence `E_i × E_i` is not the Jacobian of a smooth
  genus-two curve, and every period matrix of `E_i × E_i` is `Sp₄(ℤ)`-equivalent to `i·1₂` on the
  diagonal, where `χ₁₀` vanishes (§7.1, `[hand]`, through Weil's criterion `[memory]`).

**Links that reached classical results.**
- `NS(E × E)` as Hermitian matrices over `End(E)` and principal polarisations as unimodular
  Hermitian forms; `E × E` with CM by the maximal order of `ℚ(√−m)` contains a smooth genus-two
  curve iff `m ∉ {1, 3, 7, 15}` (Hayashida–Nishi 1965; Kani 2016) `[memory]`:
  `exists_isUnit_herm_eq_one` is the lattice half of the case `m = 1`.
- `T(E_i × E_i) = ⟨2⟩²` and singular abelian surfaces as binary forms (Shioda–Mitani 1974)
  `[memory]`; the Picard group `PSL₂(ℤ[i])` on hyperbolic `3`-space (Picard 1884) `[memory]`.
- Mukai's lattice `H^{even}(A, ℤ) = U⁴`, `v(L) = e^{c₁(L)}`, `χ = −⟨ , ⟩` (Mukai 1981, 1987);
  Riemann–Roch `χ(L) = L²/2` on an abelian surface `[memory]`.

**Not done.**
- The signature `(2, 4)` of `Ñ(A)` (`[hand]`, from the Gram matrix).
- Ampleness (`L² > 0` and `L · C > 0` on an abelian surface) and Weil's criterion (irreducible
  theta divisor iff Jacobian) are cited, so "not a Jacobian" is a reading, not a Lean statement.
- That the isometries come from derived equivalences (Mukai, Orlov); the full group of Hodge
  isometries of `H^{even}(A)`.

**Next (proposal, not agreed).**
- The same reduction over `ℤ[ρ]` (`E_ρ × E_ρ`, `m = 3`, `N(φ) ≤ α²/3`) and over `ℤ[√−2]`, where a
  second unimodular form appears, `[[2, 1 − √−2], [1 + √−2, 2]]` (minimum `2`, so not the
  identity; `[script]`, a search over a box): an explicit non-product principal polarisation,
  hence a genus-two curve on `E × E` (`m = 2`). The `ℤ[√−2]` case was taken on 6 Dec 2026: §8.19.
- `PSL₂(ℤ[i])` on the ample cone: a fundamental domain and the single cusp, in Lean.
- Promote `TauTrack/LambdaRing/Lines.lean` (still open from §8.17).

### 8.19 A genus-two curve on `E × E`, `E = ℂ/ℤ[√−2]` (6 Dec 2026)

The owner asked on 6 Dec 2026 to continue with the genus-two curve (the first proposal of §8.18,
for `ℤ[√−2]`).

**Scan (6 Dec 2026, listed).**
- Corpus: §8.18's `HermitianNS`, `PrincipalPolarisation` (`exists_sq_le` reused); S41's `act`,
  `pf`, `pfPair`. grep `Bolza|Hayashida|x⁵ − x` in `tau-track/TauTrack`: only §8.18's docstrings;
  in `docs/`: S44/S45 cite the Bolza surface as Jenni's maximum of the genus-two systole, and
  `systole_genus2.py` counts its `48` automorphisms (`S45-PROGRESS.md`, `[script]`). No Hermitian
  forms over `ℤ[√d]` for general `d`, no curve classes as `u ∧ √d·u`.
- Mathlib (octo, `--scope everything`): **`CartanMatrix.D_four`** (`D 4` with central node `1`),
  used; no class number of Hermitian forms, no genus-two Jacobian or Bolza curve (hits: class
  numbers of fields, `WeierstrassCurve`, Galois groups).
- TauCeti: **`IntegralLattice.checkerboardLattice 4`** (Conway–Sloane `D₄`),
  `representationNumber_checkerboardLattice_four_two` (`r(2) = 24`),
  `representationNumber_checkerboardLattice_four_two_mul` (`r(2m) = 24 σ_odd(m)`),
  `thetaFormRealModelCheckerboardLatticeFour_eq_neg_correctedE2` (`Θ_{D₄} = 2E₂(2τ) − E₂(τ)` on
  `Γ₀(2)`), all used through an explicit isometry. grep `Bolza|Hayashida`: nothing relevant.
- PaperLib (`gh search code`, 6 Dec 2026): `Bolza` finds only the Bolza problem of optimal
  control; `Hayashida` finds an unrelated 2026 paper on Reinhardt domains.

**`S73/GenusTwoCurve.lean`.**
- *Forms over `ℤ[√d]`, any `d`.* `hermD`, `shearD_hermD` (`φ ↦ φ + αt`), `swapD_hermD`,
  `negD_hermD` (`φ ↦ −φ`).
- *`ℤ[√−2]`: two classes.* `exists_round`: a shear gets `|Re φ′|, |Im φ′| ≤ α/2`, so
  `N(φ′) ≤ 3α²/4`. **`exists_isUnit_hermD_eq`: every positive definite unimodular binary
  Hermitian form over `ℤ[√−2]` is equivalent to `1` or to `H₂ = [[2, 1 − √−2], [1 + √−2, 2]]`.**
  If `β′ < α`, swap and descend; otherwise `α² ≤ αβ′ = 1 + N(φ′) ≤ 1 + 3α²/4` gives `α ≤ 2`, and
  `reduced_eq` finishes by cases (`α = 2` forces `φ′ = ±1 ± √−2`, normalised by `swapD`, `negD`).
  **`re_mul_H₂_mul_conjTranspose`: every value of `H₂` is `2(N a + N b + Re(b φ₂ ā))`, even**, so
  `mul_H₂_mul_conjTranspose_ne_one`: no `g`, invertible or not, has `g H₂ gᴴ = 1`.
- *Geometry, any `d`.* `vecD`, `realifyD` (`[[Re, d Im], [Im, Re]]` blocks),
  `realifyD_mulVec_vecD`; `wedge`, **`act_wedge`: `g(u ∧ v) = gu ∧ gv`**; `curveClassD p q =
  u ∧ √d·u`, **`curveClassD_eq`: it is `nsClassD (N p) (N q) (p̄q)`**;
  **`act_realifyD_curveClassD`: `g` carries the curve `(p, q)` to the curve `g(p, q)`**;
  `act_realifyD_nsClassD`: `H ↦ gHgᴴ`; `pf_nsClassD` (`det H`), `pfPair_nsClassD`,
  **`pfPair_nsClassD_curveClassD`: `L · C = αN(q) + βN(p) − 2Re(φ p q̄)`**.
  **`act_omegaD_iff`: `IsNSD` (`a₁₃ + d a₂₄ = 0`, `a₁₄ + a₂₃ = 0`) is the `−d`-eigenspace of
  `√d ∧ √d`** (`act_omegaD` gives the whole action); `eq_nsClassD_of_isNSD`.
  At `d = −1` all of this is §8.18 (`isNSD_neg_one_iff`, `nsClassD_neg_one`, `realifyD_neg_one`,
  `curveClassD_neg_one`), where `IsNS` is proved to be the Hodge condition.
- *`d = −2`, the curve.* `productD = [E × 0] + [0 × E]` (`curveClassD_add_curveClassD`),
  `L₂ = nsClassD 2 2 (1 + √−2)`, `pf_L₂ = 1`. **`principal_polarisation_two`: every Néron–Severi
  class with `L² = 2` and `L · [0 × E] > 0` is carried by `GL₂(ℤ[√−2])` to `productD` or `L₂`**;
  witness `principal_polarisation_two_witness`. **`not_act_realifyD_L₂`: no endomorphism carries
  `L₂` to `productD`.** **`pfPair_L₂_curveClassD_even`: `L₂ · C` is even for every elliptic curve
  `z ↦ (pz, qz)`**, so `≠ 1` (`pfPair_L₂_curveClassD_ne_one`), while `productD · [E × 0] = 1`;
  `pfPair_L₂_three_curves`: `L₂ · C = 2` for `E × 0`, `0 × E`, `Δ`.
- *`D₄` and its theta series.* `qL (p, q) = L₂ · C_{p,q}` on `Hom(E, A) = ℤ[√−2]²`.
  `polar_d4Vec`: on `(−√−2, 1)`, `E × 0`, `0 × E`, `(√−2, −1 + √−2)` the polar form is
  `2 · CartanMatrix.D 4`, and `det_d4Mat = 1`. `toD4 (p, q) = (e − b, a + b − e, −a + b + c + e,
  −b − c + e)` (`p = a + b√−2`, `q = c + e√−2`) is an isometry onto TauCeti's
  `checkerboardLattice 4` (`toD4_mem`, `norm_toD4`, `toD4_injective`, `exists_toD4_eq`), so
  **`ncard_qL_eq`: the maps `f : E → A` with `L₂ · f_*[E] = n` number `r_{D₄}(n)`**:
  `ncard_qL_two` (`24`),
  `ncard_qL_two_mul` (`24 σ_odd(m)` in degree `2m`), `ncard_qL_odd` (`0`).

**Script calibration** (`scratchpad`, `[script]`). Reduced unimodular forms in a box: `1` and the
four `[[2, ±1 ∓ √−2], …]`, all equivalent to `H₂`. `|U(H₂)| = 48`, `|U(1)| = 8`. The `24` vectors of
norm `2` and a `D₄` basis (found, then proved in Lean). For `y² = x⁵ − x` and
`E : y² = x³ + 4x² + 2x` (`j = 8000`), `a_p(C) ∈ {2a_p(E), −2a_p(E), 0}` at every odd `p < 200`.

**Reading.**
- *The genus-two curve.* A principal polarisation on an abelian surface is either `E₁ + E₂` with
  `E₁ · E₂ = 1`, so `L · E₁ = 1`, or the theta divisor of a smooth genus-two curve whose Jacobian
  the surface is (Weil `[memory]`). `L₂` is ample (`L₂² = 2`, `L₂ · [0 × E] = 2`, `[memory]` for the
  criterion) and meets no elliptic curve once, so `(E × E, L₂) ≅ (Jac C, Θ)` for a smooth genus-two
  curve `C`. By `principal_polarisation_two` and Torelli `[memory]`, `C` is the only genus-two curve
  with `Jac C ≅ E × E` `[hand]`.
- *Which curve.* `Aut(C) = Aut(Jac C, Θ) = U(H₂)` has order `48` (`[script]`, Torelli
  `[memory]`), and the genus-two curve with `48` automorphisms is Bolza's `y² = x⁵ − x`, with
  `Aut ≅ GL₂(𝔽₃)` `[memory]`; the point counts above agree. So the theta divisor of `L₂` is the
  Bolza curve, the surface that maximises the genus-two systole (Jenni 1984, S45 `[source]`).
- *Elliptic subcovers.* `ncard_qL_two`: `24` maps of degree `2`. They are primitive (an imprimitive
  vector has `qL ≥ 2 · 2`), hence embeddings, so they give `12` elliptic curves with `L₂ · C = 2` up
  to sign. `GL₂(𝔽₃)` has `12` non-central involutions, and each `σ` gives a degree-two cover
  `C → C/σ` `[hand]`.
- *A modular form counts the curves.* `Σ_f q^{L₂ · f_*[E] / 2} = Θ_{D₄} = 2E₂(2τ) − E₂(τ)`, weight
  two on `Γ₀(2)`: the elliptic curves on the Jacobian of the Bolza curve, counted by degree, are
  the coefficients `24 σ_odd(m)` of an Eisenstein series.
- *Hodge without Hodge theory.* For `E` with CM by `ℤ[√d]`, `√d` acts on `T` by `i√|d|` and on `T̄`
  by `−i√|d|`, so `√d ∧ √d` is `|d| = −d` on `T ⊗ T̄ ⊇ H^{1,1}` and `d` on `Λ²T ⊕ Λ²T̄`.
  `act_omegaD_iff` is that eigenvalue split; at `d = −1` it is proved to be the Hodge condition.

**Links that reached classical results.**
- Hayashida–Nishi (1965) `[memory]`: `E × E` with CM by the maximal order of `ℚ(√−m)` contains a
  smooth genus-two curve iff `m ∉ {1, 3, 7, 15}`; `principal_polarisation_two` with
  `pfPair_L₂_curveClassD_ne_one` is the lattice half of `m = 2`, and the count is one curve.
- The rank-two unimodular Hermitian lattices over `ℤ[√−2]` (two classes; `[memory]` for the
  classical tables), and the second one is `D₄` with a `ℤ[√−2]`-structure.
- Bolza's curve `y² = x⁵ − x` (1887), `Aut ≅ GL₂(𝔽₃)`, and its Jacobian `≅ E_{√−2}²` `[memory]`;
  Jenni's systole maximum (S45).
- `Θ_{D₄} = 2E₂(2τ) − E₂(τ)` and `r_{D₄}(2m) = 24 σ_odd(m)` (Jacobi; TauCeti).
- The quadratic form `f ↦ deg f*θ` on `Hom(E, A)` (Kani's work on genus-two curves with elliptic
  differentials `[memory]`).

**Not done.**
- `|U(H₂)| = 48` and `U(H₂) ≅ GL₂(𝔽₃)` in Lean (`[script]` count only).
- Ampleness, Weil's dichotomy and Torelli are cited; the identification with `y² = x⁵ − x` is by
  the automorphism count and point counts, not by an explicit period matrix.
- `IsNSD` as the Hodge condition for `d ≠ −1` is `[hand]` (the eigenvalue argument); a TauCeti
  weight-one Hodge structure for `E_{√−2}` is not built.
- `ℤ[ρ]` (`m = 3`) is not a `Zsqrtd` ring; `m = 7, 15` (no curve) and `m = 5, 6, …` are not run.

**Next (proposal, not agreed).**
- `U(H₂) ≅ GL₂(𝔽₃)` in Lean: the `24` roots are an explicit finite set (`ncard_qL_two`), and an
  isometry is fixed by the images of two of them.
- The period matrix of the Bolza curve in `ℍ₂` from `H₂` (a symplectic basis of `(ℤ⁴, Im H₂)`), and
  `χ₁₀ ≠ 0` there, the off-diagonal partner of §8.18's `i · 1₂`. Taken on 6 Dec 2026: §8.20.
- The same reduction over `ℤ[ρ]` with Eisenstein integers, and `m = 5, 6` over `ℤ[√−m]`.

### 8.20 The period matrix of `(E_{√−2}², L₂)` and `χ₁₀ ≠ 0` (6 Dec 2026)

The owner chose on 6 Dec 2026 the period matrix and `χ₁₀` (the second proposal of §8.19).

**Scan (6 Dec 2026, listed).**
- Corpus: S73 §7.1 `DiagonalOrderTwo` (`χ₁₀` vanishes to order exactly two on the diagonal, index
  one), S52 `apply_diag_eq_zero`; `Siegel/` (`PhiTenForm`, `ParityGenusTwo`, …) define `χ₁₀`
  through Fourier–Jacobi data, with no value at a CM point; S51 and S42 use Mathlib-style
  `SiegelUpperHalfSpace (Fin k)` for seeds. `scripts/numerics/systole_genus2.py` has the Bolza
  octagon and branch points, no period matrix. grep `period matrix` in `docs/`: none for Bolza.
- TauCeti: `Analysis/Complex/SiegelUpperHalfSpace.lean` (`SiegelUpperHalfSpace g`, `siegelAction`,
  `siegelNumerator`, `siegelFactor`), used (olean built 6 Dec 2026, source untouched);
  `SiegelPeriodMatrix.lean` (`siegelPeriodMatrix Ω = [Ω 1]`, `siegelLatticeMap M = M⁻ᵀ`,
  period-equivariance), whose conventions we follow without importing it.
- Mathlib: `Matrix.J`, `symplecticGroup`, `SymplecticGroup.mem_iff`,
  `PosDef.of_dotProduct_mulVec_pos`, `Matrix.inv_eq_right_inv`,
  `Matrix.mul_nonsing_inv_cancel_right`.

**`S73/BolzaPeriod.lean`.**
- *The Riemann form.* `riemannForm u v = L₂ · (u ∧ v)`, Gram matrix `gramE`,
  **`det_gramE = 1`**; bilinear, alternating (`riemannForm_add_smul_left/right`,
  `riemannForm_self`, `riemannForm_swap`). `W` is `√−2` on `ℤ⁴`, `W² = −2`;
  **`riemannForm_W`: `E(u, √−2·u) = L₂ · C_u`**, so `riemannForm_W_even`.
- *A symplectic basis.* `basisP`: `a₁ = (1 + √−2, √−2)`, `a₂ = (1, √−2)`, `b₁ = (1, 1)` (the
  diagonal), `b₂ = (−√−2, 1)`; **`basisP_symplectic`: `basisPᵀ E basisP = J`** (Mathlib's
  `J = [[0, −1], [1, 0]]`), integral inverse `basisQ`.
- *The period matrix.* `ω = i√2`, `embed : ℤ⁴ → ℂ²` with `√−2 ↦ ω` (`embed_W`: `√−2` acts as the
  scalar `ω`). **`bPer_mul_Ω`: `bPer · Ω = aPer`** for
  `Ω = (1/3)[[1 + 2ω, −1 + ω], [−1 + ω, 1 + 2ω]]`, with `det bPer = 1 + ω ≠ 0`; so `bPer⁻¹`
  sends `bᵢ ↦ eᵢ`, `aᵢ ↦ Ωeᵢ`, TauCeti's period map `(a, b) ↦ Ωa + b`. **`Ω_mem`: `Ω` lies in
  TauCeti's Siegel upper half-space** (`Im Ω = (√2/3)[[2, 1], [1, 2]]`).
- *Order eight.* **`gBolza = [[0, 1], [1, √−2]]`: `gBolza H₂ gBolzaᴴ = H₂`, `gBolza⁴ = −1`**, so it
  preserves `L₂` (`act_realifyD_gBolza`). In the basis it is `bolzaLattice`
  (`realifyD_gBolza_basisP`), and **`bolzaLattice_eq`: `bolzaLattice = bolzaSymp⁻ᵀ`**, TauCeti's
  lattice action of `bolzaSymp`. **`bolzaSymp ∈ Sp₄(ℤ)`, `bolzaSymp⁴ = −1`,
  `siegelAction_bolzaSymp`: `bolzaSymp · Ω = Ω`**, with `det(CΩ + D) = −1`.
- *`χ₁₀`.* **`not_stable_plane`: if `E(u, v) = 1`, then `span(u, v)` is not `√−2`-stable.** Proof:
  `E(u, √−2 u) = β` and `E(v, √−2 v) = −γ` are even; pairing `√−2(√−2 u) = −2u` with `v` gives
  `α² + βγ = −2`; then `α² ≡ 2 (mod 4)`. `exists_stable_plane_productD`: for the product
  polarisation, `(1, 0)` and `(√−2, 0)` span such a plane.

**Script calibration** (`[script]`). The symplectic basis and `Ω` came from a search over
`{−1, 0, 1}⁴` (`1120` bases with `Ω ∈ ℍ₂`; the smallest chosen). The `12` order-eight elements of
`U(H₂)` in a box; `bolzaSymp` from `gBolza`. Theta constants at `Ω` (`|n| ≤ 12`, `30` digits):
all ten even ones have `|θ| ≥ 0.887`, and `χ₁₀(Ω) = −2⁻¹⁴ ∏ θ² ≈ −4.43·10⁻⁵ − 5.72·10⁻⁶ i`;
at `i · 1₂` the same code gives `|χ₁₀| ≈ 3·10⁻⁷⁰`.

**Reading.**
- *Not a product.* If `M · Ω = diag(τ, τ′)` for some `M ∈ Sp₄(ℤ)`, then in the basis of `M` the
  plane `span(a₁, b₁)` is the complex line `ℂe₁` and `E(b₁, a₁) = 1`; a complex line is stable under
  the complex scalar `ω`, which is `√−2` (`embed_W`). `not_stable_plane` forbids this `[hand]`. So
  `Ω` is off the `Sp₄(ℤ)`-orbit of the diagonal, which is the zero divisor of `χ₁₀` (Igusa
  `[memory]`; the order two is §7.1): **`χ₁₀(Ω) ≠ 0`**. It is the counterpart of §8.18, where every
  period matrix of `E_i × E_i` lies on the diagonal and `χ₁₀` vanishes.
- *The curve is Bolza's.* `Ω` is fixed by `bolzaSymp`, of order eight, acting on `ℂ²` by
  `gBolza`, of trace `ω = ζ₈ + ζ₈³`. Among genus-two curves only `y² = x⁵ − x` has an automorphism
  of order eight (Bolza 1887; the groups are `C₂, V₄, D₄, C₁₀, D₆, C₃ ⋊ D₄, GL₂(𝔽₃)` `[memory]`),
  and `Aut(C) = Aut(Jac C, Θ)` (Torelli `[memory]`). On `H^{1,0}` of `y² = x⁵ − x` the map
  `(x, y) ↦ (ix, ζ₈ y)` has eigenvalues `ζ₈`, `ζ₈³` on `dx/y`, `x dx/y` `[hand]`, matching the
  trace.
- *The cusp form at a CM point.* `χ₁₀(Ω) ≠ 0` and `Ω` is a CM point (`E_{√−2}²`); the value is a
  period to the power ten times an algebraic number (Shimura `[memory]`), not computed here.

**Links that reached classical results.**
- The zero divisor of `χ₁₀` is the `Sp₄(ℤ)`-orbit of the diagonal, the products of elliptic curves
  (Igusa 1962 `[memory]`); `not_stable_plane` is the lattice form of "not a product".
- Bolza's curve, its automorphism of order eight, and its period matrix with entries in
  `ℚ(√−2)` `[memory]`; Jenni's systole maximum (S45).
- The Riemann form `E = Im H` of a principal polarisation and the normalised period matrix
  (Riemann; Siegel `[memory]`); Mathlib's `J`, TauCeti's `siegelAction` and `M⁻ᵀ` lattice action.

**Not done.**
- The step "diagonal in some basis ⇒ complex symplectic plane" and Igusa's description of the zero
  divisor are `[hand]`/`[memory]`; the value `χ₁₀(Ω)` is `[script]`, and no Lean theta constant
  is evaluated at `Ω`.
- The identification with `y² = x⁵ − x` rests on Bolza's classification and Torelli.
- `TauCeti/Analysis/Complex/SiegelPeriodMatrix.lean` is not imported (its olean is not built); we
  state `bolzaSymp⁻¹ᵀ` directly.

**Next (proposal, not agreed).**
- The whole stabiliser: `U(H₂) ≅ GL₂(𝔽₃)` of order `48`, as `Stab_{Sp₄(ℤ)}(Ω)`. Taken on 6 Dec
  2026: §8.21.
- Theta constants at `Ω` in Lean through the corpus's `Siegel/` files, for one explicit non-zero
  theta value, or a Fourier–Jacobi lower bound.
- `m = 5, 6, 7, 15` over `ℤ[√−m]`: the exceptions `7, 15` of Hayashida–Nishi need the maximal
  order `ℤ[(1 + √−m)/2]`, not a `Zsqrtd`. Taken on 6 Dec 2026: §8.30.

### 8.21 The stabiliser of `Ω` is `GL₂(𝔽₃)` (6 Dec 2026)

The owner chose on 6 Dec 2026 the whole stabiliser (the first proposal of §8.20).

**Scan (6 Dec 2026, listed).**
- octo (Mathlib, local): `Matrix.card_GL_field` (`|GL_n(𝔽_q)| = ∏ (qⁿ − qⁱ)`), `Zsqrtd.lift`,
  `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`,
  `Matrix.TransvectionStruct.det_toMatrix_prod`; nothing on unitary groups of Hermitian forms over
  `ℤ[√−d]` or on stabilisers of points of `ℍ₂`.
- TauCeti: `Analysis/Complex/SiegelUpperHalfSpace.lean` (`siegelAction`, `siegelAction_mul`), used;
  `Doubling/Siegel/Parabolic*` is about the Siegel parabolic; no Bolza or finite-stabiliser file.
- PaperLib (`gh` code search): "Bolza" hits are about optimal control; the hits for
  `GL (Fin 2) (ZMod 3)` are `TitsSystem`, `BigImage`, `SerreInvariants`, none about curves.
- Corpus: Bolza only in the S44/S45 systole notes and §8.19–§8.20 (`GenusTwoCurve`,
  `BolzaPeriod`); `U48.json` (scratch) is the script list below.

**`S73/BolzaStabiliser.lean`.**
- *The unitary group.* `K = H₂⁻¹ = [[2, −1 + √−2], [−1 − √−2, 2]]`, `det H₂ = 1`;
  **`mul_H₂_iff`: `g H₂ gᴴ = H₂ ⟺ gᴴ K g = K`**; `unitaryH₂ ≤ GL₂(ℤ[√−2])`, `gBolza_mem`.
- *Reduction at the split prime `3 = (1 + √−2)(1 − √−2)`.* `redP`, `redPbar : ℤ[√−2] → 𝔽₃`
  (`√−2 ↦ ∓1`), `redPbar_star`: `redPbar(x̄) = redP(x)`. `reduce : U(H₂) →* GL₂(𝔽₃)`.
  - **`reduce_injective`.** If `k ≡ 1 (mod 𝔭)`, then `redPbar(kᴴ) = redP(k)ᵀ = 1`, and the unitarity
    `k H₂ kᴴ = H₂` reduced by `redPbar` reads `k̄ · [[2, 0], [2, 2]] = [[2, 0], [2, 2]]` with
    `k̄ = redPbar k`; the matrix is invertible over `𝔽₃`, so `k ≡ 1 (mod 𝔭̄)` too,
    and `k ≡ 1 (mod 3)` (`dvd_of_redP`, `dvd_of_redPbar`). The rows of `k` are roots of `D₄`
    (`re_diag`: `(k H₂ kᴴ)ᵢᵢ = q_L(row)`, and §8.19's `Σ toD4Z² = q_L`), so every coordinate is
    in `{−1, 0, 1}` (`toD4Z_bound`, `root_bounds`); with `≡ 1 (mod 3)`, `omega` gives `k = 1`.
  - **`reduce_surjective`.** Mathlib's pivot lemma writes any `A ∈ GL₂(𝔽₃)` as transvections times
    a diagonal times transvections. The image is a submonoid (`imgSet`), so it suffices to lift
    the generators: `liftT01`, `liftT01'`, `liftT10`, `liftT10'` (the transvections by `±1`),
    `liftD21`, `liftD12`, `−1` (the diagonals), each checked unitary and reduced by `decide`.
  - **`unitaryEquiv : U(H₂) ≃* GL₂(𝔽₃)`**, **`card_unitaryH₂ : |U(H₂)| = 48`** (`card_GL_field`).
- *The symplectic side.* `toSymp g = −J (basisQ · realify g · basisP) J`, a monoid map
  (`toSymp_mul`), whose lattice action `M⁻ᵀ` is `g` in §8.20's basis (`latt_toSymp`);
  **`toSymp_gBolza = bolzaSymp`**.
  - **`gram_realifyD`**: `(realify g)ᵀ G (realify g) = gramOf(gᴴ K g)` and `gramOf K = G`
    (§8.20's `gramE`); `gramOf` is injective, so **`toSymp_mem_iff`: `toSymp g ∈ Sp₄(ℤ) ⟺ gᴴ K g
    = K`**.
  - **`siegelNumerator_sympOf`**: for `M = toSymp g`, written with eight integer parameters
    (`sympOf`, `toSymp_eq`), `AΩ + B = Ω(CΩ + D)` holds identically (one `linear_combination` in
    `ω² = −2`), so `siegelAction_toSymp`: every `toSymp g` with `g` unitary fixes `Ω`.
  - **`commute_Ws_of_fixed`**: conversely, `AΩ + B = Ω(CΩ + D)` has entries `x + yω` with `x, y ∈
    ℚ`; `eq_zero_of_add_ω_mul` splits them into eight integer equations, which say that `M`
    commutes with **`Ws = toSymp(√−2)`**, with blocks `A = [[−1, 1], [1, −1]]`, `B = 2`,
    `C = [[−2, 1], [1, −2]]`, `D = −A` (`Ws_eq`), and `Ws² = −2`. **`toSymp_gOf`**: a matrix
    commuting with `Ws` is `toSymp(gOf M)` with `gOf` explicit in its entries.
  - **`mem_stabΩ_iff`: `M ∈ Stab_{Sp₄(ℤ)}(Ω) ⟺ M Ws = Ws M`.** `stabΩ` is the subgroup of
    `symplecticGroup (Fin 2) ℤ` fixing `Ω` under TauCeti's `siegelAction`.
- *The theorem.* `toStab : U(H₂) →* Stab(Ω)` is injective (`toSymp` is) and surjective
  (`toSymp_gOf` plus `toSymp_mem_iff`): **`stabEquiv : Stab_{Sp₄(ℤ)}(Ω) ≃* GL₂(𝔽₃)`,
  `card_stabΩ : |Stab_{Sp₄(ℤ)}(Ω)| = 48`**, and `bolzaSymp_mem_stabΩ`.

**Script calibration** (`[script]`). The rows of a unitary `g` have `H₂`-norm `2`; a search finds
`24` such rows (the `D₄` roots), the same in the boxes `|a| ≤ 2, |b| ≤ 1` and `|a| ≤ 4, |b| ≤ 3`
for `a + b√−2`. Pairing rows with the right inner product gives `48` unitary matrices, with
determinants `±1` and `48` distinct reductions modulo `𝔭`; the lifts above were taken from that
list. The coefficient identities of `commute_Ws_of_fixed` were solved by sympy and entered as
`linear_combination` certificates scaled by `9`.

**Reading.**
- *Bolza's group.* By Torelli `Aut(C) = Aut(Jac C, Θ)`, and the automorphisms of a principally
  polarised abelian surface with period matrix `Ω` are `Stab_{Sp₄(ℤ)}(Ω)` `[memory]`; so
  `card_stabΩ` is the order `48` of `Aut(y² = x⁵ − x)`, and `stabEquiv` its structure `GL₂(𝔽₃)`
  (Bolza 1887 `[memory]`). `−1` is the hyperelliptic involution `y ↦ −y`, central, and the quotient
  `PGL₂(𝔽₃) ≅ S₄` acts on the six branch points `0, ∞, ±1, ±i` as the rotations of the octahedron
  with those vertices `[memory]`.
- *Why `𝔽₃`.* `3` splits in `ℚ(√−2)`, and modulo a split prime the Hermitian form becomes a pair
  of dual forms on `𝔽₃²` (`redPbar(x̄) = redP(x)`), so the unitary group becomes all of `GL₂`. At an
  inert prime one would get the finite unitary group `U₂(𝔽_{p²})` instead.
- *Why injective.* A finite group of integral matrices injects modulo `3` (Minkowski `[memory]`).
  Here it is made explicit: the rows are roots of `D₄`, whose coordinates are too small to be `≡ 1`
  modulo `3` without being `1`.
- *The orbifold point.* `Ω` is the point of `Sp₄(ℤ)\ℍ₂` with the largest stabiliser among
  Jacobians of smooth curves `[memory]`; together with the systole maximum (S45, Jenni) it is the
  most symmetric genus-two surface.

**Links that reached classical results.**
- The automorphism group of Bolza's curve, `GL₂(𝔽₃)` of order `48` (Bolza 1887 `[memory]`),
  reached through the unitary group of the even Hermitian form `H₂` over `ℤ[√−2]` and the period
  matrix of §8.20.
- Minkowski's lemma on finite subgroups of `GL_n(ℤ)` (reduction modulo `3` is injective)
  `[memory]`, in the explicit form of `D₄` roots.

**Not done.**
- Torelli (`Aut(C) ≅ Aut(Jac C, Θ)`, exact in genus two because the hyperelliptic involution is
  `−1`) and the identification of the curve with `y² = x⁵ − x` are `[memory]`; Lean proves the
  statement about `Ω` only.
- The action of `GL₂(𝔽₃)` on the branch points, and the map `PGL₂(𝔽₃) ≅ S₄`, are not formalised.
- The stabiliser in `Sp₄(ℝ)` (a compact group containing `Stab(Ω)`, isomorphic to `U(2)`) is not
  stated.

**Next (proposal, not agreed).**
- Theta constants at `Ω` in Lean, for one explicit non-zero theta value (§8.20's second proposal);
  `Stab(Ω)` permutes the ten even characteristics, which may fix the value up to an eighth root.
  Taken on 6 Dec 2026: §8.22.
- `m = 5, 6, 7, 15` over `ℤ[√−m]` (§8.20's third proposal).
- The action of `Stab(Ω)` on the six branch points (the vertices of the octahedron, point
  stabiliser `C₄` in `S₄`), read from its action on `H^{1,0}` as in §8.20's `ζ₈, ζ₈³` check.

### 8.22 Theta constants at `Ω`: the ten even ones are non-zero (6 Dec 2026)

The owner chose on 6 Dec 2026 a theta value at `Ω` (the first proposal of §8.21).

**Scan (6 Dec 2026, listed).**
- octo (Mathlib, local): `jacobiTheta`, `jacobiTheta₂`, `jacobiTheta₂_term`,
  `hasSum_jacobiTheta₂_term`, `summable_jacobiTheta₂_term_iff`, `norm_jacobiTheta_sub_one_le`;
  `HasSum.sum`, `HasSum.mul`, `summable_mul_of_summable_norm`, `HasSum.of_nat_of_neg_add_one`,
  `Real.quadratic_le_exp_of_nonneg`, `Real.pi_gt_d4`. Genus one only: no theta with a matrix
  argument.
- TauCeti (grep `theta`, `Theta` under `TauCeti/`): `characteristicTheta` (genus one, level `k`,
  `NumberTheory/ModularForms/JacobiTheta/Sections.lean`), `norm_jacobiTheta₂_sub_one_le` for real
  `z`, theta sections; no genus-two theta constant.
- Corpus: `Siegel/Theta.lean` (`siegelTheta L Z`, the degree-`n` theta series of a lattice;
  `siegelTheta_fromBlocks`), used; `Siegel/PhiTenOne`, `PlusSpace*` are Jacobi forms. No theta
  constant with characteristic.
- PaperLib (`gh search code`): `SiegelThreefold/SiegelIgusaTheta.lean` and `SiegelThetaChar.lean`
  treat the ten thetanullwerte as formal variables (`igusaChi10 = −2⁻¹⁴ ∏ θ_m²`, Riemann quartics,
  the `Sp₄(𝔽₂)` action); `SiegelHumbertBase.lean` has Humbert surfaces. None of the three files has
  an analytic theta series (no `cexp`, no `tsum`).

**`S73/BolzaTheta.lean`.**
- *Genus one.* `Θ c d τ = ∑_s exp(πiτ(s + c)² + 2πi(s + c)d)` for real `c, d`;
  `Θ_eq_jacobiTheta₂`: it is `e^{πiτc² + 2πicd} jacobiTheta₂(cτ + d, τ)`; `norm_thTerm`: the terms
  have absolute value `e^{−π Im τ (s + c)²}`; `Θ_add_one`. **`norm_Θ_sub_core_le`**: for
  `0 ≤ c ≤ 1`, `‖Θ − t₀ − t₋₁‖ ≤ 2r/(1 − r)`, `r = e^{−π Im τ}`.
- *Genus two.* `θ₂ a b Ω = ∑_{n ∈ ℤ²} exp(πi xᵀΩx + πi x·b)`, `x = n + a/2`, for real `a, b`.
  **`θ₂_split`**: at `Ω = [[α, β], [β, α]]`,
  `θ[a; b](Ω) = Θ[c₁; d₁](τ₁) Θ[c₂; d₂](τ₂) + Θ[c₁ + ½; d₁](τ₁) Θ[c₂ + ½; d₂](τ₂)`, where
  `τ₁ = 2(α + β)`, `τ₂ = 2(α − β)`, `c₁, c₂ = (a₁ ± a₂)/4` and `d₁, d₂ = (b₁ ± b₂)/2`. The proof
  cuts `ℤ²` by the parity of `n₁ + n₂` (`splitEquiv`). `θ₂_swap`: `x₁ ↔ x₂`.
- *At Bolza's `Ω`.* `τ₁ = 2√−2`, `τ₂ = (4 + 2√−2)/3`, `Im τ₂ = y = 2√2/3`, `Im τ₁ = 3y`. Every
  term has absolute value a power of `q = e^{−π√2/24}` (`norm_thTerm_τ₁`, `norm_thTerm_τ₂`).
  **`qB_le : q ≤ 0.832`, `qB_ge : 0.81 ≤ q`**; the tails are `≤ 0.0003` at `τ₁` and `≤ 0.112` at
  `τ₂`.
- *The four cases* (leading term `ℓ`, then `‖θ − ℓ‖ < ‖ℓ‖`):
  - `a = (0, 0)`, any real `b`: `ℓ = 1`, **`norm_θ₂_sub_one_lt`: `‖θ[0; b](Ω) − 1‖ < 1/2`**;
  - `a = (1, 1)`, `b₁ = b₂`: `ℓ = 2e^{πiτ₂/4}`, `‖ℓ‖ = 2q⁴` (`θ₂_ne_zero₁₁`);
  - `a = (1, 0)`, `b₁ = 0`: two equal leading products, `ℓ = 2e^{πi(τ₁ + τ₂)/16}`
    (`lead₁₀`, `θ₂_ne_zero₁₀`);
  - `a = (0, 1)`, `b₂ = 0`: by the swap (`θ₂_ne_zero₀₁`).
- *The ten.* `evenChar` lists them; `exists_evenChar_iff` (by `decide`): exactly those with
  `a₁b₁ + a₂b₂` even. **`θ₂_evenChar_ne_zero`** and **`thetaChi10_ne_zero`:
  `−2⁻¹⁴ ∏ θ_m(Ω)² ≠ 0`.**
- *Explicit.* **`θ₂_zero_Ω`: `θ₀₀(Ω) = θ(2√−2) θ((4 + 2√−2)/3) + θ₂(2√−2) θ₂((4 + 2√−2)/3)`**,
  with Mathlib's `jacobiTheta` and `θ₂ = Θ[½; 0]`.
- *Corpus link.* `intLattice = ℤ·1 ⊂ ℝ`; **`θ₂_zero_eq_siegelTheta`:
  `θ[0; 0](Z) = siegelTheta ℤ Z`** for every `Z`, so `siegelTheta_intLattice_Ω_ne_zero`.

**Script calibration** (`[script]`, mpmath at 30 digits, `|n| ≤ 14`).
- The split agrees with the direct sum to `10⁻³⁰` for all ten characteristics.
- `θ[00;00] = θ[00;10] = θ[00;01] = θ[10;01] = θ[01;10] ≈ 1.05142 + 0.08954 i` and
  `θ[11;00] ≈ 0.68015 + 0.80678 i`: six of absolute value `1.05523`.
  `θ[00;11] ≈ 0.84565 − 0.26878 i`, `θ[10;00] = θ[01;00] ≈ 0.78802 + 0.40791 i`,
  `θ[11;11] ≈ 0.26878 + 0.84565 i`: four of absolute value `0.88734`.
- `−2⁻¹⁴ ∏ θ_m² ≈ −4.43457·10⁻⁵ − 5.72496·10⁻⁶ i`, the value of §8.20.
- `q = 0.831004…`; in every case `|θ − ℓ|/|ℓ| ≤ 0.31`.

**Reading.**
- *A second route to `χ₁₀(Ω) ≠ 0`.* §8.20 used lattices (no complex hyperbolic plane) and Igusa's
  zero divisor. Here Igusa's product `χ₁₀ = −2⁻¹⁴ ∏ θ_m²` `[memory]` and ten explicit
  non-vanishings. The two routes share only Igusa.
- *Six and four.* For `M ∈ Stab(Ω)` the theta transformation formula gives
  `θ[M·m](Ω) = (phase) · det(CΩ + D)^{1/2} θ[m](Ω)` `[memory]`, and `|det(CΩ + D)| = 1` because `M`
  has finite order and `det(CZ + D)` is a cocycle. So `|θ_m(Ω)|` is constant on the orbits of
  `GL₂(𝔽₃)` on even characteristics. Through `Sp₄(𝔽₂) ≅ S₆` these are the ten splittings of the
  six branch points into two triples `[memory]`. `PGL₂(𝔽₃) ≅ S₄` rotates the octahedron with
  vertices `0, ∞, ±1, ±i`; its orbits on splittings are the `4` pairs of opposite faces and the
  `6` others `[hand]`. This matches the `6 + 4` of the script.
- *Humbert.* The shape `[[α, β], [β, α]]` is the Humbert surface `H₄`. The map
  `(u, v) = (z₁ + z₂, z₁ − z₂)` takes the Jacobian onto `E_{α+β} × E_{α−β}`, with `α + β = √−2` and
  `α − β = (2 + √−2)/3`, both with CM by `ℤ[√−2]`. The split is the theta formula of this
  `(2, 2)`-isogeny `[memory]`. It is the off-diagonal companion of `siegelTheta_fromBlocks`:
  theta sees diagonal blocks, here on an index-two sublattice.
- *Exact values.* `θ(2√−2)`, `θ₂(2√−2)` and the values at `(4 + 2√−2)/3` are CM values, products
  of `Γ(1/8)Γ(3/8)`-type periods and algebraic numbers (Chowla–Selberg `[memory]`); not computed.

**Links that reached classical results.**
- Igusa's `χ₁₀ = −2⁻¹⁴ ∏ θ_m²` (Igusa 1962, 1964 `[memory]`), at Bolza's point, with all ten
  factors proved non-zero.
- The theta formula of a `(2, 2)`-split Jacobian on the Humbert surface `H₄` (Humbert 1899;
  van der Geer, *Hilbert modular surfaces* IX `[memory]`).
- Riemann's theta constants with characteristics and the ten even ones; Mathlib's `jacobiTheta`
  and the corpus's `siegelTheta` meet at `θ₀₀(Ω)`.

**Not done.**
- The identification of `−2⁻¹⁴ ∏ θ_m²` with the corpus's `χ₁₀` (Igusa's theorem) is `[memory]`.
  There is no theta transformation formula in Lean, so the `6 + 4` pattern and the equalities
  `θ[00;00] = θ[00;10] = …` are `[script]`, with the orbit count `[hand]`.
- Exact values (Chowla–Selberg) not attempted; the odd theta constants (which vanish) not stated.

**Next (proposal, not agreed).**
- The theta transformation formula on characteristics for the generators of `Stab(Ω)`, to prove
  the `6 + 4` pattern and the equalities among the ten values. Taken on 6 Dec 2026: §8.23.
- `m = 5, 6, 7, 15` over `ℤ[√−m]` (§8.20's third proposal).
- `Stab(Ω)` on the six branch points, read from `H^{1,0}` (§8.21's third proposal).

### 8.23 The theta transformation law at `Ω`: six and four (6 Dec 2026)

The owner chose on 6 Dec 2026 the theta transformation formula (the first proposal of §8.22).

**Scan (6 Dec 2026, listed).**
- octo (Mathlib, local; "theta function with characteristics transformation under symplectic
  matrix", "theta constant genus two transformation formula Sp4"): `jacobiTheta_S_smul`,
  `jacobiTheta_T_sq_smul`, `SymplecticGroup.transpose_mem`, `ModularForm.eta_comp_eq_csqrt_I_inv`,
  with §8.22's `jacobiTheta₂_functional_equation`. Genus one only: no transformation law for a
  theta with matrix argument or with characteristics.
- TauCeti (`Analysis/Complex/SiegelUpperHalfSpace.lean`): `siegelAction`, `siegelFactor`,
  `siegelNumerator`, `isUnit_det_siegelFactor`, `siegelAction_map_im_map_ofReal`
  (`Im(M · Ω) = Q⁻ᴴ (Im Ω) Q⁻¹`, `Q = CΩ + D`), used. Grep `Theta` under `TauCeti/`:
  `MulChar/ThetaChar.lean` (theta series of a Dirichlet character) and the genus-one `Sections`.
- Corpus: `Siegel/ThetaInversion.lean`, `ThetaInversionGeneral.lean`, `ThetaInversionLattice.lean`
  invert `Z ↦ −Z⁻¹` for lattice theta series (`siegelTheta_inversion`): the full inversion, with
  no characteristic, not the partial `J₁`. `Hub/ThetaPoisson.lean` and `Hub/ThetaLanden.lean`
  are read-only for this strand and not imported.
- PaperLib: §8.22's listing (the thetanullwerte are formal variables there).

**`S73/BolzaThetaTransform.lean`.**
- *Summability and parity.* `summable_thTerm2`: the series converges on the whole Siegel space
  (`quad_lower`: a positive definite `Im Ω` bounds the quadratic form below).
  `θ₂_add_two_left`: `θ[a + 2k; b] = θ[a; b]`; `θ₂_add_two_right`:
  `θ[a; b + 2k] = e^{πi a·k} θ[a; b]`; **`norm_θ₂_congr`**: `|θ[a; b]|` depends only on
  `(a, b) mod 2`.
- *Translations.* `transl p r s = [[1, B], [0, 1]]`, `B = [[p, r], [r, s]]`; **`θ₂_transl`**:
  `θ[a; b](Ω + B) = e^{iφ} θ[a; b + Ba + diag B](Ω)`, `φ` real; `norm_θ₂_transl`.
- *Rotations.* `rot U V = [[U, 0], [0, Vᵀ]]` with `UV = 1`; `siegelAction_rot`: `R · Ω = UΩUᵀ`;
  **`θ₂_rot`**: `θ[a; b](UΩUᵀ) = θ[Uᵀa; Vb](Ω)`.
- *Partial inversion.* `J1` is `S` on the first coordinate; `siegelAction_J1`:
  `J₁ · Ω = [[−1/τ, z/τ], [z/τ, τ′ − z²/τ]]` for `Ω = [[τ, z], [z, τ′]]`. **`θ₂_J1`**:
  `θ[a; b](J₁ · Ω) = (−iτ)^{1/2} e^{πi a₁b₁/2} θ[(b₁, a₂); (−a₁, b₂)](Ω)`. Summing over `n₁` first
  (`tsum_swap`), the inner sum is `jacobiTheta₂` at `−1/τ`, and Mathlib's
  `jacobiTheta₂_functional_equation` (Poisson summation in one variable) inverts it.
- *The invariant.* **`det_im_siegelAction`: `det Im(M · Ω) = det Im Ω / |det(CΩ + D)|²`**.
  `thetaInv a b Ω = det(Im Ω) |θ[a; b](Ω)|⁴`; `Covariant M σ`: `M` is symplectic and
  `thetaInv m (M · Ω) = thetaInv (σ m) Ω` on the Siegel space; `Covariant.mul`;
  `covariant_transl`, `covariant_rot`, `covariant_J1`, with `σT`, `σR`, `σJ` on integer
  characteristics.
- *Bolza's word.* **`bolzaSymp_word`** (by `decide`):
  `bolzaSymp = J₁ R_u J₁ R_n T_{E₂₂} R_l T_{E₁₂+E₂₁} R_s`, with `u = [[1, −1], [0, 1]]`,
  `n = diag(−1, 1)`, `l = [[1, 0], [−1, 1]]` and `s` the swap; `covariant_bolza`.
- *Orbits.* `σB_evenZ` (by `decide`): mod `2`, `bolzaSymp` permutes the ten even characteristics
  (indices of `evenChar`) by `(0 1 8 5)(2 7)(3 4 6 9)`; `evenChar_pS`: the swap by
  `(1 2)(4 6)(5 7)`. `thetaAbs_pB`, `thetaAbs_pS`, **`thetaAbs_orbit_six`**: `|θ_m(Ω)|` is
  constant on `{[00; 00], [00; 10], [00; 01], [10; 01], [01; 10], [11; 00]}`;
  **`thetaAbs_orbit_four`**: and on `{[00; 11], [10; 00], [01; 00], [11; 11]}`.
- *The two values differ.* By `θ₂_split` and `Θ_one_right`, `θ[00; 00] = P + Q` and
  `θ[00; 11] = P − Q`, with `P = Θ₀₀(τ₁)Θ₀₀(τ₂)` and `Q = Θ[½; 0](τ₁)Θ[½; 0](τ₂)`; the difference
  of the squared moduli is `4 Re(PQ̄)`. The leading term `L = 4e^{πi(τ₁+τ₂)/4} = 4e^{−πy}e^{πi/3}`
  of `Q` has `Re L = 2e^{−πy} ≥ 0.0994` (`re_lead`, `exp_neg_pi_yB_ge`). With §8.22's tails,
  `‖Q − L‖ ≤ 0.0252`, `‖P − 1‖ ≤ 0.1654` and `‖Q‖ ≤ 0.2384`, so `Re(PQ̄) > 0`
  (`re_mul_conj_pos`). **`thetaAbs_three_lt_zero`: `|θ[00; 11](Ω)| < |θ[00; 00](Ω)|`**, and
  **`thetaAbs_eq_iff`: the level sets of `|θ_m(Ω)|` are exactly the two orbits.**

**Script** (`[script]`; exact integer arithmetic for the group, mpmath at 40 digits, `|n| ≤ 16`,
for the values).
- The word for `bolzaSymp` was found by reducing it to the three kinds of generator.
- `⟨bolzaSymp, R_s⟩` has 48 elements, all fixing `Ω`: the whole `Stab(Ω)` of §8.21. Its image on
  the ten characteristics mod `2` has 24 elements (the kernel is `±1`) and acts on the four as
  all of `S₄`: `PGL₂(𝔽₃) ≅ S₄`.
- **The fourth powers are exact multiples.** With `t = θ[00; 00](Ω)⁴`, `θ_m(Ω)⁴/t` is `1` at
  indices `0, 1, 2, 5, 7`, `−1` at `8`, `i/2` at `4, 6` and `−i/2` at `3, 9`, to `10⁻⁴⁰`. So the
  two moduli are in ratio exactly `2^{−1/4}` (`0.88734/1.05523`).

**Reading.**
- *Why the modulus.* Igusa's formula carries an eighth root of unity and a branch of
  `det(CΩ + D)^{1/2}` `[memory]`; in `det(Im Ω)|θ|⁴` both disappear, because
  `det Im(M · Ω)` absorbs `|det(CΩ + D)|²`. At a fixed point `det Im` is unchanged, so
  `|θ_{σm}(Ω)| = |θ_m(Ω)|` without §8.22's appeal to the finite order of `M`.
- *Partial inversion is genus one.* `J₁` inverts one coordinate, and the genus-two law reduces to
  Jacobi's in that variable. This is the corpus's move in `ThetaInversion.lean` (degree `n`
  brought down to degree one), made coordinate by coordinate.
- *Six and four, and Thomae.* By Thomae's formula `[memory]`, `θ[η_S]⁴` is a constant times the
  products of differences of branch points within each triple of the splitting `S`. For Bolza's
  octahedron `0, ∞, ±1, ±i`: a pair of opposite faces, e.g. `{∞, 1, i} | {0, −1, −i}`, gives
  `|(1 − i) · 1 · i · (i − 1)| = 2`; a splitting with an antipodal pair in one triple, e.g.
  `{∞, 0, 1} | {−1, i, −i}`, gives `|(−1) · 2 · 2i| = 4` `[hand]`. The ratio `1/2` is the script's
  `|θ_four|⁴/|θ_six|⁴`, so the four are the pairs of opposite faces and the six the others.

**Links that reached classical results.**
- The theta transformation formula (Igusa 1964; Mumford, *Tata Lectures on Theta I*, II.5
  `[memory]`), in modulus form, for translations, rotations and the partial inversion.
- Jacobi's inversion `θ(−1/τ) = (−iτ)^{1/2} θ(τ)` (Poisson summation; Mathlib) as the engine of
  the partial inversion.
- The octahedral symmetry of Bolza's curve (Bolza 1887 `[memory]`) on its ten even theta
  constants: orbits `6 + 4`, proved distinct; with Thomae's formula (1870 `[memory]`) for the
  ratio, by script and hand.

**Not done.**
- That translations, rotations and `J₁` generate `Sp₄(ℤ)`, and the law for every `M`: only
  Bolza's word is used.
- The phases: the complex equalities `θ[00; 00] = θ[00; 10] = …` (§8.22) and the fourth-power
  table are `[script]`; Lean has the moduli and their inequality, not the ratio `2^{−1/4}`.
- `⟨bolzaSymp, R_s⟩ = Stab(Ω)` and the image `S₄` are `[script]` (the order 48 is §8.21's, in
  Lean); the match with opposite faces is `[hand]`.

**Next (proposal, not agreed).**
- **`θ[00; 00](Ω)⁴ = 2i θ[00; 11](Ω)⁴`** in Lean: by the split it is `(P + Q)⁴ = 2i(P − Q)⁴`, an
  identity between CM theta values at `2√−2` and `(4 + 2√−2)/3`; or Thomae's formula at Bolza's
  curve. Taken on 6 Dec 2026: §8.24.
- `m = 5, 6, 7, 15` over `ℤ[√−m]` (§8.20's third proposal).
- `Stab(Ω)` on the six branch points, read from `H^{1,0}` (§8.21's third proposal); with it the
  octahedron reading of the orbits.

### 8.24 The ratio 2: `θ[00; 00](Ω)⁴ = 2i θ[00; 11](Ω)⁴` (6 Dec 2026)

The owner chose on 6 Dec 2026 to prove the ratio (the first proposal of §8.23).

**Scan (6 Dec 2026, listed).** octo (Mathlib, local; "Jacobi quartic identity theta3^4 =
theta2^4 + theta4^4", "Thomae formula theta constants branch points hyperelliptic"):
`jacobiTheta`, `jacobiTheta_eq_tsum_nat`, `jacobiTheta_T_sq_smul`, `jacobiTheta_eq_jacobiTheta₂`,
`mdifferentiable_jacobiTheta`; no Jacobi quartic identity and no Thomae formula. §8.23's TauCeti
and corpus listings stand. The route below needs neither.

**The route.** The stabiliser fixes `θ⁴` within each orbit up to sign, but cannot compare the
orbits. The split supplies one relation across them: with `P = A₃B₃`, `Q = A₂B₂`, `R = A₂B₃` and
`S = A₃B₂` (genus-one thetas `A` at `τ₁`, `B` at `τ₂`),
`θ[00; 00] = P + Q`, `θ[00; 11] = P − Q`, `θ[11; 00] = R + S`, `θ[11; 11] = S − R`, and `PQ = RS`.
With `θ[11; 00]⁴ = −θ[00; 00]⁴` and `θ[11; 11]⁴ = θ[00; 11]⁴` from the stabiliser this leaves
`θ[00; 00]⁴ = ±2i θ[00; 11]⁴`, and one inequality fixes the sign.

**`S73/BolzaThetaRatio.lean`.**
- *Signs.* `sgn`, `cexp_int_mul_pi_I`: `e^{πin} = (−1)ⁿ`.
- *`θ⁴` mod 2.* **`th4_congr`**: for integer characteristics `θ[m]⁴` depends only on `m mod 2`
  (the phase `e^{πi a·k}` of `θ₂_add_two_right` has fourth power `1`).
- *The law for `θ⁴`.* `Cov4 M ε σ`: `θ[m]⁴(M · Ω) = ε(m) det(CΩ + D)² θ[σ m]⁴(Ω)` with `ε`
  integer valued; **`Cov4.mul`**, with `εmul` and TauCeti's cocycle `siegelFactor_mul_of_isUnit`.
  `cov4_transl`: `ε = (−1)^{pa₁² + 2ra₁a₂ + sa₂² + 2pa₁ + 2sa₂}`; `cov4_rot`: `ε = 1`,
  `det² = 1`; `cov4_J1`: `((−iτ)^{1/2})⁴ = −τ²`, so `ε = −1`.
- *Bolza.* `εB`, `cov4_bolza`; `εB_evenZ` (by `decide`): the signs `1, −1, 1, −1, 1, 1, −1, 1,
  −1, 1` on `evenChar`; `det_siegelFactor_bolzaSymp`: `det(CΩ + D) = −1`; **`θv_pB`:
  `θ_i(Ω)⁴ = ε_i θ_{pB i}(Ω)⁴`**; `θv_pS`: `θ_{pS i}(Ω) = θ_i(Ω)` exactly.
- *The split at four characteristics.* **`θv_split`**: `θ[00; 00] = A₃B₃ + A₂B₂`,
  `θ[00; 11] = A₃B₃ − A₂B₂`, `θ[11; 00] = A₂B₃ + A₃B₂`, `θ[11; 11] = A₃B₂ − A₂B₃`, with
  `A₃, A₂ = Θ₀₀, Θ[½; 0]` at `τ₁` and `B₃, B₂` the same at `τ₂`.
- *Two cases.* **`quartic_two_cases`**: from `U⁴ = −X⁴`, `V⁴ = Y⁴`, `U² − V² = X² − Y²` and
  `X ≠ 0`, `2Y² = (1 ∓ i)X²`. Here `X, Y, U, V = θ[00; 00], θ[00; 11], θ[11; 00], θ[11; 11]`; the
  first two relations are `θv_pB` along `0 → 1 → 8` and `9 → 3`, the third is `PQ = RS`.
- *The sign.* `im_lead`: `Im(4e^{πi(τ₁+τ₂)/4}) = 2√3 e^{−πy} ≥ 0.1721`;
  **`im_mul_conj_neg`: `Im(A₃B₃ · conj(A₂B₂)) < 0`**, with §8.23's `‖Q − L‖ ≤ 0.0252`,
  `‖P − 1‖ ≤ 0.1654` and `‖Q‖ ≤ 0.2384`; `normSq_lt`: `|Q| < |P|`; `sq_ne_of_im_neg`: then
  `2(P − Q)² ≠ (1 + i)(P + Q)²`, since `Im((P − Q)²(P̄ + Q̄)²) = 4(|P|² − |Q|²) Im(PQ̄) < 0`.
- *Results.* **`θv_zero_pow_four`: `θ[00; 00](Ω)⁴ = 2i θ[00; 11](Ω)⁴`**. **`θv_pow_four_table`**
  (and `θv_pow_four_eq`): the ten ratios `θ_m⁴/θ[00; 00]⁴` of §8.23's script.
  **`thetaAbs_six_four`**: `|θ|⁴` on the six is twice `|θ|⁴` on the four.
  **`thetaChi10_sq`: `(−2⁻¹⁴ ∏ θ_m(Ω)²)² = −2⁻³² θ[00; 00](Ω)⁴⁰`**.

**Script** (`[script]`, mpmath at 40 digits). The signs `εtab` were checked against §8.23's table
before the Lean (all ten agree); `(−2⁻¹⁴ ∏ θ_m²)²` and `−2⁻³² θ₀₀⁴⁰` agree to `10⁻⁴⁰`.

**Reading.**
- *Symmetry within orbits, one relation across.* In genus one at `τ = i` the same shape gives
  `θ₃(i)⁴ = 2θ₄(i)⁴`: `S` gives `θ₂(i) = θ₄(i)`, and Jacobi's `θ₃⁴ = θ₂⁴ + θ₄⁴` gives the `2`
  `[hand]`. Here the stabiliser plays `S`, and `PQ = RS` from the split plays Jacobi's identity.
- *Thomae.* The ratio `1/2` that Thomae's formula predicts by hand (§8.23) is now a theorem,
  without Thomae. The sign `2i` rather than `−2i` is fixed by `Im(PQ̄) < 0`, that is, by `Q`
  pointing along `e^{πi/3}`.
- *`χ₁₀`.* At Bolza's point Igusa's ten-fold product collapses to one theta constant:
  `χ₁₀(Ω)² = −2⁻³² θ₀₀(Ω)⁴⁰` (`[memory]` for Igusa's identification). An exact `θ₀₀(Ω)` would
  give `χ₁₀(Ω)` exactly.

**Links that reached classical results.**
- Thomae's formula at Bolza's curve (Thomae 1870 `[memory]`), for the ratio of fourth powers of
  the two orbits: reached without Thomae, from the transformation law, the split and one sign.
- The fourth-power theta transformation formula (Igusa 1964 `[memory]`), with its signs explicit
  for translations, rotations and the partial inversion.
- Igusa's `χ₁₀ = −2⁻¹⁴ ∏ θ_m²` at Bolza's point, reduced to one theta constant.

**Not done.**
- The values themselves: `θ[00; 00] = θ[00; 10] = …` as complex numbers (§8.22) are `[script]`;
  they need the eighth roots of unity of the full law.
- An exact `θ₀₀(Ω)` (Chowla–Selberg), hence an exact `χ₁₀(Ω)`; Thomae's formula in general.

**Next (proposal, not agreed).**
- The law for `θ²`, with fourth roots of unity, to prove the equal values within the orbits.
  Taken on 6 Dec 2026: §8.25.
- `m = 5, 6, 7, 15` over `ℤ[√−m]` (§8.20's third proposal).
- `Stab(Ω)` on the six branch points, read from `H^{1,0}` (§8.21's third proposal).

### 8.25 The ten values: `θ_m(Ω)` as `θ[00; 00](Ω)` times an eighth root (6 Dec 2026)

The owner chose on 6 Dec 2026 to prove the equal values by the law for `θ²` (the first proposal
of §8.24).

**Scan (6 Dec 2026, listed).** octo (Mathlib, local; "theta function with characteristic
transformation formula eighth root of unity", "square of theta constant under symplectic
transformation"): `jacobiTheta_S_smul`, `jacobiTheta_T_sq_smul`,
`ModularForm.eta_comp_eq_csqrt_I_inv`, `ZMod.χ₈`, `SymplecticGroup.mem_iff'`; nothing in genus
two. TauCeti at `0ebf08e`: the theta
directories `Analysis/Complex/Theta`, `NumberTheory/ModularForms/JacobiTheta` and `ThetaSeries`
are genus one or lattice theta series; of the two files that mention `SiegelUpperHalfSpace`,
neither mentions theta. So the law for `θ²` with characteristics is built here, from §8.23's
generators.

**The route.** Squaring keeps more than the fourth power does. `θ[m]²` still depends only on
`m mod 2`, and `((−iτ)^{1/2})² = −iτ` has no branch, so each generator acts on `θ²` by a power of
`i` times `det(CΩ + D)`. At Bolza's point this gives `θ_i² = i^{e_i} θ_{pB i}²`. Each such
relation leaves a sign, and one inequality per relation fixes it: the value lies within its
leading term's own length of that term, and the leading terms point in known directions.

**`S73/BolzaThetaValues.lean`.**
- *Powers of `i`.* `cexp_int_mul` (`e^{nz} = (e^z)ⁿ` for `n ∈ ℤ`), `cexp_int_mul_half_pi_I`
  (`e^{nπi/2} = iⁿ`), `I_zpow_emod` (`iⁿ = i^{n mod 4}`).
- *`θ²` mod 2.* **`th2_congr`**: the phase `e^{πi a·k}` of `θ₂_add_two_right` squares to `1`.
- *The law for `θ²`.* `Cov2 M k σ`: `θ[m]²(M · Ω) = i^{k(m)} det(CΩ + D) θ[σ m]²(Ω)`;
  **`Cov2.mul`** (exponents add along words, `kmul`). `cov2_transl`:
  `k = −(pa₁² + 2ra₁a₂ + sa₂² + 2pa₁ + 2sa₂)`, `det = 1`; `cov2_rot` (with `det V = d = ±1`):
  `k = 1 − d`, `det = d`; `cov2_J1`: `k = 3 + 2a₁b₁`, `det = τ₁₁`.
- *Bolza.* `kB`, `cov2_bolza`; `kB_evenZ` (by `decide`): `kB + 2 ≡ e_i mod 4` with
  `e = (0, 3, 0, 3, 0, 0, 3, 0, 1, 2)` on `evenChar`; **`θv_sq_pB`: `θ_i(Ω)² = i^{e_i}
  θ_{pB i}(Ω)²`**.
- *Leading terms.* `ℓ10_eq`: `case₁₀`'s leading term is `2e^{−πy/4} e^{πi/12}` for every `d` (the
  two `d`-phases cancel); `ℓ11_eq`: `case₁₁`'s is `2e^{−πy/4} e^{πi/3}`. `near₁₀`, `near₁₁`:
  `‖θ − ℓ‖ < ‖ℓ‖` at `a = (1, 0)` and `a = (1, 1)`; `near_three`: `‖θ[00; 11] − 1‖ ≤ 0.4038`
  (`P − Q` with `‖P − 1‖ ≤ 0.1654`, `‖Q‖ ≤ 0.2384`).
- *The sign test.* **`ne_neg_of_near`**: if `‖x − ℓ‖ < ‖ℓ‖` and `Re(y ℓ̄) ≥ 0` then `x ≠ −y`
  (`|y + ℓ|² = |y|² + |ℓ|² + 2 Re(y ℓ̄)`); `re_mul_nonneg`: `Re(y w) ≥ 0` when `‖y − 1‖ ≤ ρ` and
  `ρ ‖w‖ ≤ Re w`; `re_ge_of_polar`: for `w = r e^{iφ}` this is `ρ ≤ cos φ`.
- *Results.* **`θv_values`**, with `ζ = e^{πi/4}`:
  `θ[00; 10] = θ[00; 01] = θ[10; 01] = θ[01; 10] = θ[00; 00]`, `θ[11; 00] = ζ θ[00; 00]`,
  `θ[10; 00] = θ[01; 00] = ζ θ[00; 11]`, `θ[11; 11] = i θ[00; 11]`, and
  `2 θ[00; 11]² = (1 − i) θ[00; 00]²` (from the split's `θ[11; 00]² − θ[11; 11]² = θ[00; 00]² −
  θ[00; 11]²`, with no case analysis). **`θv_three`: `θ[00; 11](Ω) = κ θ[00; 00](Ω)`**,
  `κ = 2^{−1/4} e^{−πi/8}` (`κ_sq`: `2κ² = 1 − i`).

In each row `y = c·b` with `b = θ₀₀` or `θ[00; 11]`, `w = c ℓ̄ = r e^{iφ}`, and `‖b − 1‖ ≤ ρ`.

| relation | leading term `ℓ` | `φ` | `ρ` | `ρ ≤ cos φ` |
|---|---|---|---|---|
| `θ[00; 10] = θ[00; 00]` | `1` | `0` | `1/2` | `1/2 ≤ 1` |
| `θ[10; 01] = θ[00; 00]` | `2e^{−πy/4} e^{πi/12}` | `−π/12` | `1/2` | `cos(π/3) ≤ cos(π/12)` |
| `θ[11; 00] = ζ θ[00; 00]` | `2e^{−πy/4} e^{πi/3}` | `−π/12` | `1/2` | `cos(π/3) ≤ cos(π/12)` |
| `θ[10; 00] = ζ θ[00; 11]` | `2e^{−πy/4} e^{πi/12}` | `π/6` | `0.4038` | `0.4038 ≤ √3/2` |
| `θ[11; 11] = i θ[00; 11]` | `2e^{−πy/4} e^{πi/3}` | `π/6` | `0.4038` | `0.4038 ≤ √3/2` |
| `θ[00; 11] = κ θ[00; 00]` | `1` | `−π/8` | `1/2` | `cos(π/3) ≤ cos(π/8)` |

The exact relations `θ[00; 01] = θ[00; 10]`, `θ[01; 00] = θ[10; 00]` and `θ[01; 10] = θ[10; 01]`
are §8.24's swap `θv_pS`.

**Script** (`[script]`, mpmath at 40 digits). `e_i` from the word, both by exact bookkeeping
and from `θ_i²/θ_{pB i}²` numerically (`1, −i, 1, −i, 1, 1, −i, 1, i, −1`). The five relations
hold to `10⁻⁴⁰`, and `κ θ[00; 00](Ω) ≈ 0.84565 − 0.26879 i` is §8.22's `θ[00; 11](Ω)`.

**Reading.**
- *One number.* Every even theta constant at `Ω` is `θ[00; 00](Ω)` times `1` (five times),
  `e^{πi/4}`, or `2^{−1/4}` times `e^{−πi/8}`, `e^{πi/8}` (twice), `e^{3πi/8}`. The six have
  `|θ| = |θ₀₀|`, the four `|θ| = 2^{−1/4}|θ₀₀|`; §8.24's fourth powers are the fourth powers of
  these constants.
- *Eighth roots, not fourth.* The law for `θ²` only reaches `i^k`; the values carry `ζ = e^{πi/4}`
  and `e^{πi/8}`, the eighth and sixteenth roots that the full law for `θ` (Igusa's `κ(M)`)
  would carry. Here they come from square roots of `i` and `(1 − i)/2`, with the branch fixed by
  inequalities instead of by the multiplier.
- *Genus one.* At `τ = i`: `θ₂(i) = θ₄(i) = 2^{−1/4} θ₃(i)` `[hand]`, the same `2^{−1/4}`
  between the orbit of `θ₃` and the orbit of `θ₂, θ₄` under `S`.

**Links that reached classical results.**
- The theta transformation formula for `θ²` with characteristics (Igusa 1964, Mumford's Tata
  lectures `[memory]`), made explicit for translations, rotations and the partial inversion.
- The values of the ten even theta constants at Bolza's point up to one common factor, which
  Thomae's formula gives up to sign by hand (`[memory]`); reached here with the signs.
- `2^{−1/4}` between the two orbits, as `θ₂(i)/θ₃(i)` in genus one (`[memory]`).

**Not done.**
- `θ[00; 00](Ω)` itself (Chowla–Selberg), hence `χ₁₀(Ω)` exactly.
- The full law for `θ` with Igusa's eighth root `κ(M)`; here only its square.

**Next (proposal, not agreed).**
- `θ₀₀(Ω)` by Chowla–Selberg over `ℚ(√−2)`: Bolza's Jacobian is built from `E_{√−2}` (§8.19),
  so `θ₀₀(Ω)²` is expected to be a period of `E_{√−2}` times an algebraic number.
  Taken on 6 Dec 2026: §8.26.
- `m = 5, 6, 7, 15` over `ℤ[√−m]` (§8.20's third proposal).
- `Stab(Ω)` on the six branch points, read from `H^{1,0}` (§8.21's third proposal).

### 8.26 `θ[00; 00](Ω)` by Chowla–Selberg: Gamma values at Bolza's point (6 Dec 2026)

The owner asked on 6 Dec 2026 for `θ₀₀(Ω)` by Chowla–Selberg (the first proposal of §8.25).

**Scan (6 Dec 2026, listed).**
- Mathlib at `31ce06e`: `NNReal.agm` with `agm_eq_agm_gm_am`, `min_le_agm`, `agm_le_max`,
  `agm_mul_distrib`; `jacobiTheta₂_functional_equation`; `Real.Gamma_mul_Gamma_one_sub`,
  `Real.Gamma_one_half_eq`, `ProbabilityTheory.beta`; the one-dimensional change of variables
  `integral_image_eq_integral_abs_deriv_smul`; `sin_pi_div_eight`, `cos_pi_div_eight`. No file
  mentions `Gamma (1 / 8)` (grep).
- TauCeti at `0ebf08e`: `Analysis/SpecialFunctions/EllipticIntegral/` (`ls`: `AGM/`, `Algebraic`,
  `Asymptotic`, `BrentSalamin`, `Carlson/`, `Cubic`, `Elementary`, `Ellipse`, `Gauss`,
  `Hypergeometric`, `ImaginaryModulus`, `Landen`, `Legendre`, `Lemniscate`, `ModulusDerivative`,
  `Monotonicity`, `RealPeriod`, `Relation`, `Trigonometric`) has Gauss's
  `legendreK_eq_pi_div_two_mul_agm`, `legendreK_eq_integral_algebraic`,
  `integrableOn_legendreF_algebraic_integrand`, and at `ℚ(i)` the singular value
  `legendreK_one_div_sqrt_two`: `K(1/√2) = Γ(1/4)²/(4√π)`. `Beta/Basic.lean`:
  `integral_rpow_mul_one_sub_rpow`, `integral_one_sub_rpow_rpow` (`u = t^p`).
  `JacobiTheta/OneVariable.lean`: `jacobiTheta_one_add_I_mul_pos`,
  `tendsto_jacobiTheta_comap_im_atTop`. `NumberField/Quadratic/ChowlaSelberg.lean`:
  `chowlaSelberg_classMean`, the class-mean form
  `(1/h) ∑_C log(4π Im τ_C |η(τ_C)|⁴) = γ + log(2π/√D) − L′(1, χ)/L(1, χ)`, by Kronecker's limit
  formula. No file mentions `Gamma (1 / 8)` or `K(√2 − 1)` (grep).
- PaperLib (gh code search over `google-deepmind`): "legendreK Gamma", "Gamma 1/8 legendreK",
  "complete elliptic integral Gamma(1/8)", "lemniscate singular value K": no hits.
  `PlanarChowlaSelberg.lean` is the Fourier–Bessel expansion of the Epstein zeta function (Chowla
  and Selberg's other formula); `QuarterPeriod.lean` and `JacobiQuotient.lean` are Jacobi elliptic
  functions.
- Own corpus: S54 `KroneckerCM` (the Lerch value of `η(i)`), S56 `Period27`; nothing at `√−2`.

The class-mean formula reaches `log |η(√−2)|` through `L′(1, χ₋₈)/L(1, χ₋₈)`, and Lerch's formula
for that ratio in `log Γ(a/8)` is not in the libraries. The route here goes through elliptic
integrals instead, where Gauss's theorem and the beta integrals are library inputs.

**The route.** Four steps.
1. *Genus one* (`BolzaThetaNull`, a9a7f77). The split at `Ω` (`τ₁ = 2√−2`, `τ₂ = 2 − 1/z`,
   `z = (1 + √−2)/2`) and inversion give `θ₀₀(Ω) = ((√2 − i)/2)^{1/2}(θ₃² + iθ₂²)(√−2)`. The
   singular modulus `θ₂(√−2)² = (√2 − 1)θ₃(√−2)²` comes from `−1/(√−2/2) = √−2` and Landen, with
   no quadratic solved. So `θ₀₀(Ω) = ((√2 − i)/2)^{1/2}(1 + (√2 − 1)i) θ₃(√−2)²`.
2. *Jacobi by the AGM* (`ThetaAGM`, c12a1b2). On the imaginary axis, doubling `y` sends
   `(θ₃², θ₄²)` to its arithmetic and geometric means (Landen, including `θ₃θ₄(τ) = θ₄(2τ)²`, which
   needs `θ[½; ½] = 0`). Both tend to `1`, so `agm(θ₃², θ₄²) = 1`, and Gauss gives
   `θ₃(√−2)² = 2K(√2 − 1)/π` once `θ₄⁴ = 2(√2 − 1)θ₃⁴` (inversion and Landen at `√−2`).
3. *Beta integrals* (`SingularK`, dd3d0b1). `σ(t) = (t² − k₂)/(k₂√(1 + t⁴))`, `k₂ = √2 − 1`, maps
   `[0, 1]` increasingly onto `[−1, 1]`, and
   `2K(k₂) = k₂⁻¹ ∫₀¹ (1 + k₂t²)(1 − t⁸)^{−1/2} dt = k₂⁻¹(B(1/8, ½) + k₂ B(3/8, ½))/8`.
   Reflection at `1/8` and `3/8`, with `sin(π/8) = k₂ cos(π/8)`, gives the Gamma value.
4. *`χ₁₀`* (`SingularK`, f8e456e). With §8.25's table, `∏ (θ_m/θ₀₀)² = κ⁸ζ₈⁶i² = −i/4`, so
   `χ₁₀(Ω) = i 2⁻¹⁶ θ₀₀(Ω)²⁰`: the value itself, where §8.24 had its square.

**`S73/ThetaAGM.lean`.**
- `Θ_half_half`: `θ[½; ½] = 0` (the terms at `s` and `−1 − s` cancel); `landen_three_four`:
  `θ₄(τ)θ₃(τ) = θ₄(2τ)²`; `Θ_zero_half_eq`: `θ₄(τ) = θ₃(τ + 1)`.
- `Θ_zero_half_pos`, `Θ_zero_zero_pos`: `θ₄(iy)` and `θ₃(iy)` are positive reals (TauCeti's
  `θ(1 + iy) > 0`, then `θ₃ = θ₄(2τ)²/θ₄`); `t3`, `t4`, `landen_real`.
- `aS`, `bS` (the squares along `2ⁿy`, in `ℝ≥0`), `agm_succ`, `tendsto_t3`, `tendsto_t4`;
  **`agm_theta_sq`: `agm(θ₃(iy)², θ₄(iy)²) = 1`**.
- `Θ_zero_half_ω_pow_four`: `θ₄(√−2)⁴ = 2(√2 − 1)θ₃(√−2)⁴`;
  **`Θ_ω_sq_eq_legendreK`: `θ₃(√−2)² = 2K(√2 − 1)/π`**.

**`S73/SingularK.lean`.**
- `k₂`, `k₂_sq` (`k₂² = 1 − 2k₂`); `σ`, `σ'`, `hasDerivAt_σ`, `strictMonoOn_σ`, `σ_image`;
  `σ_product`: `(1 − σ²)(1 − k₂²σ²) = (2t/r²)²(1 − t⁴)` with `r² = 1 + t⁴`; `abs_σ'_smul`.
- `integral_Icc_g` (evenness), **`two_mul_legendreK_k₂`**; `integral_rpow_mul_one_sub_rpow_pow`:
  `∫₀¹ t^{pc−1}(1 − t^p)^{b−1} dt = B(c, b)/p`; `two_mul_legendreK_k₂_beta`.
- `sin_pi_div_eight_eq`; **`legendreK_k₂`: `K(√2 − 1) = Γ(1/8)Γ(3/8)/(16 sin(π/8)√π)`**.
- `θv_zero_gamma`; **`θv_zero_chowla_selberg`:
  `θ₀₀(Ω) = e^{πi/8}((√2 − i)/2)^{1/2} Γ(1/8)Γ(3/8)/(2π)^{3/2}`**.
- `vtab`, `θv_eq_vtab`, `prod_vtab_sq`, `thetaChi10_eq`; **`thetaChi10_chowla_selberg`:
  `χ₁₀(Ω) = −2⁻¹⁶((√2 − i)/2)¹⁰(Γ(1/8)Γ(3/8))²⁰/(2π)³⁰`**.

All with standard axioms.

**Script** (`[script]`, mpmath at 30–40 digits). `K(√2 − 1) = 1.6455683952934580…` by `ellipk`
and by the Gamma value; `θ₀₀(Ω) ≈ 1.0514212674 + 0.0895434860 i` by the closed form, by the
reduction with `θ₃(√−2)`, and by the split's theta sums; `χ₁₀(Ω) ≈ −4.43457 × 10⁻⁵ −
5.72496 × 10⁻⁶ i`.

**Reading.**
- *One period.* Every number attached to `Ω` so far is `P = Γ(1/8)Γ(3/8)/(2π)^{3/2}` to a power
  times an algebraic number: `θ₀₀(Ω) = e^{πi/8}((√2 − i)/2)^{1/2} P`, the other nine by §8.25's
  eighth roots, `∏ θ_m(Ω)² = ((√2 − i)/2)¹⁰ P²⁰/4` and `χ₁₀(Ω) = −2⁻¹⁶((√2 − i)/2)¹⁰ P²⁰`.
  Chowla–Selberg's product `∏_{a mod 8} Γ(a/8)^{χ₋₈(a)/2}` (`w = 2`, `h = 1`) is
  `(Γ(1/8)Γ(3/8)/(Γ(5/8)Γ(7/8)))^{1/2}`, and reflection pairs `5/8, 7/8` with `3/8, 1/8`, so it
  is `Γ(1/8)Γ(3/8)` up to `π` and algebraic numbers `[hand]`.
- *The quotient curve.* With `u = t²` the integrand is `(1 + k₂u) du/(2√(u(1 − u⁴)))`, a holomorphic
  differential on Bolza's curve `y² = u(1 − u⁴)`. The Möbius map `u ↦ (1 − u)/(1 + u)` permutes the
  six branch points `0, ∞, ±1, ±i`, fixes `k₂`, and changes the sign of `σ` `[hand]`, so `σ²` is
  a coordinate on the quotient. The elliptic integral is Jacobi's reduction of a genus-two period
  by an automorphism, and its modulus `k₂` is that of `E_{√−2}` (§8.19) `[hand]`.
- *The flow.* Landen's doubling is the AM–GM step, and the theta-AGM identity reads `K` off the
  invariant of the flow; the cusp, where only the constant term survives, fixes the invariant to
  `1`.

**Links that reached classical results.**
- Jacobi's `θ₃(τ)² = 2K/π` (1829) through Gauss's AGM (1799), reached from the split's Landen
  formulas at `diag(τ, τ)`.
- The singular modulus `k₂ = √2 − 1` at `τ = √−2` (Jacobi; the classical tables of singular
  moduli `[memory]`).
- `K(√2 − 1) = Γ(1/8)Γ(3/8)/(16 sin(π/8)√π)`, the classical singular value (Borwein–Borwein,
  *Pi and the AGM*, the table of `K(k_r)` at `r = 2` `[memory]`), and the Chowla–Selberg formula
  for `ℚ(√−2)` (Chowla–Selberg 1967 `[memory]`).
- `χ₁₀` at a CM point as a power of the Chowla–Selberg period times an algebraic number, the shape
  that Shimura's theory of CM values predicts `[memory]`.

**Not done.**
- (Corrected in §8.27: not in Mathlib or TauCeti, but PaperLib proves Lerch's formula.)
  Lerch's formula for `L′(1, χ)/L(1, χ)` in `log Γ(a/D)`, which would join TauCeti's class-mean
  formula at `D = 8` to this value through `2η³ = θ₂θ₃θ₄`.
- Igusa's eighth root `κ(M)` (§8.25).

**Next (proposal, not agreed).**
- *Taken on 6 Dec 2026: §8.27.* `η(√−2)` both ways: `2η(τ)³ = θ₂θ₃θ₄` gives `η(√−2)³ = ½(k₂k₂′)^{1/2}(2K(k₂)/π)^{3/2}` from
  these files `[hand]`; with Lerch's formula, TauCeti's class-mean identity at `D = 8` becomes a
  theorem about the same number.
- The other class-number-one discriminants by the same chain (singular modulus, AGM, one beta
  substitution): `D = 3, 4, 7, 8, 11, 19, …`; `D = 4` is TauCeti's lemniscate value.
- `m = 5, 6, 7, 15` in genus two (§8.20's third proposal), now with a route to the values.

### 8.27 `η(√−2)` both ways: theta and Tau Ceti's class mean at `D = 8` (6 Dec 2026)

The owner asked on 6 Dec 2026 for `η(√−2)` both ways (the first proposal of §8.26).

**Scan (6 Dec 2026, listed).**
- Mathlib at `31ce06e`: `ModularForm.eta`, `eta_comp_eq_csqrt_I_inv` (`η(−1/z) = (√i)⁻¹√z η(z)`,
  `Discriminant.lean`), `eta_ne_zero`; `Complex.sqrt a = a^{1/2}` (`RCLike/Sqrt.lean`);
  `deriv_riemannZeta_zero` (`ζ′(0) = −½ log 2π`, Lerch at `a = 1`);
  `HurwitzZeta.differentiableAt_hurwitzZeta`. No derivative of `hurwitzZeta a` at `0` for other
  `a`: grep `deriv (hurwitzZeta`, `deriv (fun s => hurwitzZeta`, `deriv (hurwitzZetaEven`: none;
  octo ("derivative of Hurwitz zeta at s = 0 equals log Gamma(a) minus half log 2 pi", top 8):
  differentiability lemmas, `deriv_riemannZeta_zero`, `hasDerivAt_Gamma_one_half`.
- TauCeti at `0ebf08e`: `JacobiTheta/Product.lean` (`jacobiTheta_eq_tprod`, the triple product);
  `JacobiTheta/EtaQuotient.lean` (`jacobiTheta_two_mul_eq_eta_div`,
  `θ₃(2τ) = η(2τ)⁵/(η(τ)²η(4τ)²)`, the template for `θ₄`); `QPochhammer.lean`
  (`tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul`); `DedekindEta/Basic.lean`
  (`eta_eq_exp_mul_tprod`); `DedekindEta/LimitFormula.lean` (`logPeriod`);
  `NumberField/Quadratic/ChowlaSelberg.lean` (`chowlaSelberg_classMean`,
  `chowlaSelberg_classMean_fundamentalDiscriminantChar`); `Quadratic/RingOfIntegers.lean`
  (`discr_eq_four_mul_of_mod_four_ne_one`, `ringOfIntegersAlgEquivGen`);
  `NumberField/ClassNumber/SmallDiscriminant.lean` (principal when `[K : ℚ] = 2`, `|d_K| ≤ 9`);
  `Multiquadratic/FundamentalDiscriminant/Values.lean`
  (`fundamentalDiscriminantChar_natCast_eq_jacobiSym`). `ls NumberField/WorkedExamples`:
  `Cubic148`, `Cubic23`, `DedekindCubic`, `FifthCyclotomic`, `GaussianRationals`, `Sqrt2`,
  `Sqrt3`, `Sqrt5`, `SqrtNegFive`; no `ℚ(√−2)`, and `GaussianRationals/Invariants.lean` is the
  template. `ls LSeries/Lerch`: `Comparison`, `Differential`, `Integral`, `Series`,
  `ZetaComparison` (the Lerch transcendent `Φ(z, s, c)`); `ls LSeries/HurwitzZeta`: `Basic`,
  `Growth`, `Values` (`ζ(0, x) = ½ − x`); grep `deriv.*hurwitzZeta`: none.
- PaperLib (`google-deepmind/formal-papers` at `91adefe`, 5 Dec 2026, Lean v4.36.0):
  **`PaperLib/NumberTheory/LSeries/HurwitzZetaDerivative.lean` proves Lerch's formula** for
  Mathlib's Hurwitz zeta, `HurwitzZeta.deriv_hurwitzZeta_eq_log_Gamma`:
  `∂_s ζ(0, x) = log Γ(x) − ½ log 2π` for `x ∈ (0, 1]`, through the Euler–Maclaurin continuation
  `Complex.hurwitzZetaCont` (`Complex.deriv_hurwitzZetaCont_zero`). Its PaperLib import closure
  (`DigammaMultiplication`, `LogGammaFourier`, `Polygamma`) has no `megatheorem`, `axiom` or
  `sorry` (grep of the fetched files; not built). Found through `gh search code "Lerch"` over
  `google-deepmind`: `formal-papers-2023` `arxiv/2306.12565` (Reynolds) uses it in
  `ConstantAndStieltjesEvaluations.lean` and has the complex form `exp_deriv_hurwitzZetaCont_zero`
  in `ComplexZetaGamma.lean`; `formal-papers-2026` `arxiv/2601.10753` `ZetaDeterminant.lean` has
  Lerch at `½` only (`deriv_hurwitzZeta_half_zero`).
- AxiomMath (`gh search code` for "Lerch", "hurwitzZeta", "Lerch hurwitzZeta",
  "deriv hurwitzZeta Gamma", "logGamma hurwitzZeta"): Appell–Lerch sums in `HigherDyson3`,
  word matches in `Stacks` and `CFSG`, uses of `hurwitzZeta` in `RiemannJensen`,
  `LeanEval-solutions`, `ZetaZerosV2`, `PartitionZheng`, `PrimeNumberTheoremAnd`; paths only, not
  opened.
- Own corpus: S54 `KroneckerCM` (`kronecker_at_I`, the class mean at `D = 4` by our own limit
  formula); S73 `ThetaAGM`, `SingularK` (§8.26). `grep -rln Lerch` over `tau-track/TauTrack`,
  `docs`, `scripts`: `KroneckerCM.lean`, `S73-PLAN.md`, `STRUCTURES.md`; no proof.
- **Correction.** §8.26 said Lerch's formula is not in the libraries. It is not in Mathlib or
  TauCeti; PaperLib proves it (above). §8.26's PaperLib search used other terms.

**Way 1: theta** (`S73/EtaSqrtTwo.lean`, 9b7e087, 65a1366).
1. *Jacobi's eta quotient* `θ₄(2τ)η(2τ) = η(τ)²` (`jacobiTheta_two_mul_add_one_mul_eta`). Here
   `θ₄(2τ) = θ₃(2τ + 1)`, and the triple product at `2τ + 1` is the one at `2τ` with `q ↦ −q`:
   `θ₄(2τ) = ∏(1 − q^{2n+1})² ∏(1 − q^{2n+2})`, `q = e^{2πiτ}`. Euler's product splits into odd and
   even factors (TauCeti), so `θ₄(2τ) · e^{πiτ/6}∏(1 − q^{2n}) = (e^{πiτ/12}∏(1 − qⁿ))²`.
2. *Inversion, squared*: `η(−1/z)² = −iz η(z)²` (`eta_neg_inv_sq`), from Mathlib's law; squaring
   removes the branch of `√z`.
3. *At `τ = ω/2`*, `ω = √−2`: `−1/ω = ω/2`, so `θ₄(ω)η(ω) = η(ω/2)² = √2 η(ω)²` and
   **`θ₄(√−2) = √2 η(√−2)`** (`Θ_zero_half_ω_eq_eta`), a positive real (`eta_ω_eq_t4`).
4. *Gamma values.* §8.26's `θ₄(ω)⁴ = 2(√2 − 1)θ₃(ω)⁴` and `θ₃(ω)² = 2K(k₂)/π` give
   `η(ω)⁴ = 2(√2 − 1)K(k₂)²/π²`; `K(k₂) = Γ(1/8)Γ(3/8)/(16 sin(π/8)√π)` and
   `sin²(π/8) = (2 − √2)/4` give **`η(√−2)⁴ = (Γ(1/8)Γ(3/8))²/(32√2 π³)`** and
   **`η(√−2) = (Γ(1/8)Γ(3/8))^{1/2}/(2^{11/8}π^{3/4})`** (`eta_ω_pow_four`, `eta_ω_eq`).
5. *Back to genus two*: **`θ[00; 00](Ω) = 2^{5/4} e^{πi/8}((√2 − i)/2)^{1/2} η(√−2)²`**
   (`θv_zero_eq_eta_sq`).

This uses `θ₄ = η(τ/2)²/η(τ)` in place of §8.26's `2η³ = θ₂θ₃θ₄`: no cube roots, and `θ₂` is not
needed.

**Way 2: Tau Ceti's class mean** (`S73/EtaSqrtTwoClassMean.lean`, aef45b7, 7c51a88). For `K`
generated by `θ` with `minpoly ℤ θ = X² + 2`:
1. `d_K = −8` and `h_K = 1` (`discr_eq_neg_eight`, `classNumber_eq_one`): Tau Ceti's radicand
   theory (`−2 ≡ 2 mod 4`, so `𝓞_K = ℤ[θ]`) and its Minkowski criterion, as in its `ℚ(i)` example.
2. `σ(𝓞_K) = ℤ + ℤ√−2` for every embedding `σ : K → ℂ` (`image_one_eq_span`): `σ(θ)² = −2`, so
   `σ(θ) = ±√−2`, and every integer is `a + bθ` (`ringOfIntegersAlgEquivGen`).
3. Tau Ceti's theorem with one class and `τ = √−2` (`classMean_eight`):
   `log(4π√2 |η(√−2)|⁴) = γ + log(2π/√8) − L′(1, χ₋₈)/L(1, χ₋₈)`.
4. Way 1 gives `4π√2 |η(√−2)|⁴ = (Γ(1/8)Γ(3/8))²/(8π²)` (`logPeriod_ω`), hence
   **`L′(1, χ₋₈)/L(1, χ₋₈) = γ + log(4√2 π³) − 2 log(Γ(1/8)Γ(3/8))`** (`logDeriv_LFunction_one`).
5. `Γ(1/8)Γ(3/8)Γ(5/8)Γ(7/8) = 2√2 π²` (`gamma_eighths_prod`, reflection and
   `sin(π/8) sin(3π/8) = √2/4`), and `χ₋₈ = (+, +, −, −)` at `1, 3, 5, 7` (`χK_values`, Tau
   Ceti's Jacobi symbols and `norm_num`), so the same number is
   **`γ + log 2π − ∑_{a odd} χ₋₈(a) log Γ(a/8)`** (`logDeriv_LFunction_one_lerch_sum`): Lerch's
   formula at `D = 8`.

All with standard axioms.

**The comparison.** The two ways meet at `log |η(√−2)|`. Way 1 reaches it from the lattice
(theta, Landen, the AGM, beta integrals). Way 2 is Kronecker's limit formula summed over the class
group, which writes the same number through `L′/L(1, χ₋₈)`. With Lerch's formula the analytic side
is a Gamma value by itself; here Way 1 supplies the value, and Lerch's formula at `D = 8` comes out
as a theorem. Making Way 2 independent needs Lerch at `a = 1/8, 3/8, 5/8, 7/8` and the functional
equation of `L(s, χ₋₈)` (next proposal).

**Script** (`[script]`, mpmath at 25–30 digits). `η(√−2) = 0.6904728558654830349…` by the
`q`-product and by the Gamma value; `L(1, χ₋₈) = 1.1107207345395915… = π/(2√2)`;
`L′/L(1, χ₋₈) = −0.0207114057992909588708…` by `mpmath.dirichlet`, by the closed form and by
Lerch's sum; `Γ(1/8)Γ(3/8)Γ(5/8)Γ(7/8) = 27.915456798555518… = 2√2π²`;
`η(√−2)²/P = 2^{−5/4}` with `P = Γ(1/8)Γ(3/8)/(2π)^{3/2}`.

**Reading.**
- *Both sides.* Way 1 lives on the `q`-expansion side (products and theta series), Way 2 on the
  Dirichlet side (`ζ_K = ζ · L(χ₋₈)`). Kronecker's limit formula joins them, as in S54's
  `kronecker_at_I` at `D = 4`.
- *One period.* `η(√−2)² = 2^{−5/4}P`, so every number attached to Bolza's `Ω` in §8.25–§8.26 is
  an algebraic multiple of a power of `η(√−2)²`: genus two at `Ω` is carried by eta at the CM
  point of its elliptic factor `E_{√−2}` (§8.19).
- *Euler's split.* Step 1 uses the split `∏(1 − qⁿ) = ∏_{odd} · ∏_{even}`, the split behind
  Euler's odd-parts/distinct-parts identity
  (TauCeti's `tprod_one_add_pow_mul_tprod_one_sub_pow_odd`).

**Links that reached classical results.**
- `θ₄(τ) = η(τ/2)²/η(τ)` (Jacobi, *Fundamenta Nova* 1829 `[memory]`), from TauCeti's triple
  product at `−q`.
- `η(√−2) = (Γ(1/8)Γ(3/8))^{1/2}/(2^{11/8}π^{3/4})`, the Chowla–Selberg value at discriminant `−8`
  (Chowla–Selberg 1949/1967 `[memory]`).
- `L′(1, χ₋₈)/L(1, χ₋₈) = γ + log 2π − ∑ χ₋₈(a) log Γ(a/8)`, Lerch's formula (1897 `[memory]`) at
  `D = 8`, reached from theta and the class mean rather than from Hurwitz zeta.

**Not done.**
- Way 2 by itself: Lerch's formula is proved in PaperLib, which is not a dependency of tau-track
  (Lean v4.36.0 there, v4.37.0-rc1 here). **Done in §8.28** (6 Dec 2026).
- `L(1, χ₋₈) = π/(2√2)` in Lean (the class number formula at `D = 8`; `[script]` only).

**Next (proposal, not agreed).**
- *Way 2 independent* (**done, §8.28**). Bring in Lerch's formula (PaperLib's `deriv_hurwitzZeta_eq_log_Gamma` and
  its three PaperLib imports, or our own proof by the same Euler–Maclaurin route), write
  `L(s, χ₋₈) = 8^{−s} ∑ χ₋₈(a) ζ(s, a/8)`, use the functional equation to pass from `s = 0` to
  `s = 1`, and get `η(√−2)` from Tau Ceti's class mean alone. Then the two ways are two proofs.
- *All `h = 1` at once.* With that, the class mean gives `|η(τ_D)|` for `D = 3, 4, 7, 8, 11, 19,
  43, 67, 163` from Lerch alone; the theta route checks `D = 4` (TauCeti's lemniscate) and `D = 8`.
- `m = 5, 6, 7, 15` in genus two (§8.20's third proposal), now with `η` at the CM points as the
  period.

### 8.28 `η(√−2)` the second way on its own: Lerch, the functional equation, the class mean (6 Dec 2026)

The owner asked on 6 Dec 2026 for "Way 2 independent" (§8.27's first proposal). The choice between
depending on PaperLib and copying its proof was left open; a dependency is not practical (PaperLib
builds on Lean v4.36.0, tau-track on v4.37.0-rc1, with different Mathlib and Tau Ceti pins), so
the proof is copied with credit.

**Replaced 8 Dec 2026.** The copy below is deleted; Lerch's formula is now our own proof,
`Zeros/LerchStirling.lean` (`deriv_hurwitzZeta_zero`): the second-order Euler–Maclaurin continuation
`ζ(s, a) = a^{1−s}/(s − 1) + a^{−s}/2 + s(s + 1) ∫₀^∞ P(t)(t + a)^{−s−2} dt`, `P = (fract t − fract t²)/2`,
whose kernel at `s = 0` is Tau Ceti's Stieltjes form of Stirling's remainder (STRUCTURES 1.143). The
paragraph that follows records the copy as it was.

**Lerch's formula on our pin** (`S73/PaperLibLerch.lean`, f44f8b8, deleted 8 Dec 2026). PaperLib's
`HurwitzZetaDerivative.lean` (`google-deepmind/formal-papers` at `91adefe`, Apache 2.0, copyright
"The PaperLib contributors"), with its header and licence line kept and a note of the changes: its
two PaperLib imports (`DigammaMultiplication`, `LogGammaFourier`) and its closing section on
`ζ′(−2)` and `ζ′(−1)` (which needs PaperLib's Glaisher–Kinkelin constant) are removed, and
`digamma` is imported publicly from Mathlib and Tau Ceti. Nothing else changed; it builds in about
two seconds with standard axioms. The names are PaperLib's (`Complex.hurwitzZetaCont`,
`HurwitzZeta.deriv_hurwitzZeta_eq_log_Gamma`), so a later import of the original replaces the
file. The proof: the Euler–Maclaurin continuation of `ζ(s, a)` to `Re s > −1`, its derivative at
`s = 0` as a function of `a`, and the Bohr–Mollerup characterisation of `log Γ` (convexity,
`f(a + 1) = f(a) + log a`, `f(1) = 0`).

**The functional equation in logarithmic derivatives** (`S73/EtaSqrtTwoLerch.lean`, 8660258).
For a primitive odd character `χ` mod `N` with `χ⁻¹ = χ` and `L(0, χ) ≠ 0`:
**`L′/L(1, χ) + L′/L(0, χ) = γ + log(2π/N)`** (`logDeriv_LFunction_one_add_zero`).
1. Mathlib: `Λ(1 − s) = N^{s − 1/2} ε(χ) Λ(χ⁻¹, s)` with `Λ = L · Γℝ(s + 1)`; `χ⁻¹ = χ`.
2. Differentiate at `s = 0`: `−Λ′(1) = N^{−1/2}ε (log N · Λ(0) + Λ′(0))`, and `Λ(1) = N^{−1/2}ε Λ(0)`,
   so `−Λ′/Λ(1) = log N + Λ′/Λ(0)`. The root number cancels; it is never computed.
3. `L′/L = Λ′/Λ − Γℝ′/Γℝ(s + 1)` (Mathlib's `logDeriv_div`), with Tau Ceti's
   `Γℝ′/Γℝ(s) = ψ(s/2)/2 − (log π)/2` and Mathlib's `ψ(1/2) = −γ − 2 log 2`, `ψ(1) = −γ`.
4. `L(1, χ) ≠ 0` (Mathlib's non-vanishing) makes `Λ(1) ≠ 0`.

**Level 8 from Hurwitz zeta.** Mathlib defines `L(s, χ) = 8^{−s} ∑_{j mod 8} χ(j) ζ(s, j/8)` for
every `s`, so `L(s, χ₋₈) = 8^{−s}(ζ(s, 1/8) + ζ(s, 3/8) − ζ(s, 5/8) − ζ(s, 7/8))`
(`LFunction_eq_hz`; the even residues are non-units, `MulChar.map_nonunit`).
- **`L(0, χ₋₈) = 1`**: Tau Ceti's `ζ(0, a) = 1/2 − a` gives `(3 + 1 + 1 + 3)/8`.
- **`L′(0, χ₋₈) = −log 8 + S`**, `S = log Γ(1/8) + log Γ(3/8) − log Γ(5/8) − log Γ(7/8)`
  (`hasDerivAt_LFunction_zero`): Lerch's `∂ₛζ(0, a) = log Γ(a) − ½ log 2π` at the four points
  (the `½ log 2π` cancel because `∑ χ(a) = 0`) and `d/ds 8^{−s} = −log 8` at `0`.
- Transport to the level `|d_K|` of `χ_K` by `subst` on `N = 8` (`LFunction_zero_of_eq_eight`).

**`χ_K` and the class mean.** `χ_K` is Tau Ceti's `fundamentalDiscriminantCharCast`, primitive
(`isPrimitive_fundamentalDiscriminantCharCast`), quadratic, and odd (`χ_K(−1) = sign d_K = −1`).
So **`L′/L(1, χ₋₈) = γ + log 2π − S`** (`logDeriv_LFunction_one_eq`), now from the Hurwitz side.
Tau Ceti's model `QuadraticAlgebra ℚ (−2) 0` of `ℚ(√−2)` with its integral generator meets
§8.27's hypotheses (`minpoly_integralSqrt_omega`, `adjoin_integralSqrt_omega`), so the class mean
holds unconditionally: **`log(4π√2 |η(√−2)|⁴) = S − log √8`** (`logPeriod_ω_eq`). The reflection
product `Γ(1/8)Γ(3/8)Γ(5/8)Γ(7/8) = 2√2π²` turns `e^S` into `(Γ(1/8)Γ(3/8))²/(2√2π²)`, so
**`|η(√−2)|⁴ = (Γ(1/8)Γ(3/8))²/(32√2π³)`** (`norm_eta_ω_pow_four`).

**The sign.** `η(iy)` is a positive real for `y > 0` (`eta_I_mul`): `e^{−πy/12}` and each
`1 − e^{−2πny}` are positive reals, the partial products lie in the closed set `[0, ∞) ⊂ ℂ`, so
the infinite product does too, and `η ≠ 0`. Hence
**`η(√−2) = (Γ(1/8)Γ(3/8))^{1/2}/(2^{11/8}π^{3/4})`** (`eta_ω_eq_classMean`), the value of
§8.27's `eta_ω_eq`. All with standard axioms.

**Independence, checked.** A scratch command walked the dependency closure of
`eta_ω_eq_classMean` (about 90 000 constants, 6 Dec 2026). It contains no constant of
`EtaSqrtTwo`, `ThetaAGM` or `BolzaThetaRatio` and nothing about `K(k)`. The S73 constants it uses
are `ω`, `Im ω > 0`, the number-field lemmas of `EtaSqrtTwoClassMean` (`χ_K`, `d_K = −8`,
`h_K = 1`, `σ(𝓞_K) = ℤ + ℤ√−2`, `classMean_eight`, `χK_values`, `gamma_eighths_prod`) and the
trigonometric values `sin(π/8)`, `cos(π/8)`, `sin(3π/8)` of `SingularK`. The only theta-named
constants in it come from Mathlib's `HurwitzZetaOdd` and `JacobiTheta.TwoVariable`: Mathlib builds
the Hurwitz zeta function as a Mellin transform of Jacobi's theta kernel. So the two evaluations
share no step; Way 2 meets theta only inside the definition of `L(s, χ)`.

**Script** (`[script]`, mpmath at 30 digits; numerical derivatives agree to about 10 digits).
`L(0, χ₋₈) = 1`; `L′(0, χ₋₈) = 0.3563625954303…` and `−log 8 + S = 0.3563625954303…`;
`L′/L(1) + L′/L(0) = 0.33565118969…` and `γ + log(π/4) = 0.33565118963…`; Lerch at `a = 1/8`:
`1.1004798243…` both ways.

**Reading.**
- *Two proofs, one number.* Way 1 goes through the lattice (theta, Landen, the AGM, beta
  integrals). Way 2 goes through the Dirichlet side: Lerch at `s = 0`, the functional equation to
  `s = 1`, and Kronecker's limit formula summed over the (single) ideal class. They agree on
  `η(√−2)`, and §8.27's `logDeriv_LFunction_one_lerch_sum` and this file's
  `logDeriv_LFunction_one_eq` are the same Lerch formula at `D = 8`, reached from opposite ends.
- *The root number is invisible.* Logarithmic derivatives see `Λ(1 − s) = εN^{s−1/2}Λ(s)` only
  through `log N`; the Gauss sum `i√8` of `χ₋₈` never enters.
- *`s = 0` is the easy end.* At `s = 0` the Hurwitz sum is a finite sum of `log Γ`; at `s = 1` it
  is the class mean of `log |η|`. The functional equation is the bridge between the two.

**Links that reached classical results.**
- `L′/L(1, χ) + L′/L(0, χ) = γ + log(2π/N)` for odd primitive real `χ`: the logarithmic form of
  the functional equation (Dirichlet–Hurwitz `[memory]`).
- `L(0, χ₋₈) = 1 = 2h/w`: the class number formula at `s = 0` for `ℚ(√−2)` (`h = 1`, `w = 2`),
  here as a Hurwitz computation (Dirichlet 1839 `[memory]`).
- `η(√−2)` by Lerch and the class mean: the route of Chowla and Selberg (1949/1967 `[memory]`)
  at `D = 8`, in Lean on Tau Ceti's class mean.

**Not done.**
- `L(1, χ₋₈) = π/(2√2)` in Lean (§8.27); with the functional equation it is `Λ(1) = εΛ(0)/√8`,
  which needs the root number after all.
- PaperLib's `ζ′(−1)` (Glaisher–Kinkelin) and `ζ′(−2)` were not copied.

**Next (proposal, not agreed).**
- *All `h = 1` at once* (§8.27; **done, §8.29**): `logDeriv_LFunction_one_add_zero` and Lerch are general, so the
  class mean gives `|η(τ_D)|` for `D = 3, 4, 7, 8, 11, 19, 43, 67, 163` once `L(0, χ_D)` and
  `L′(0, χ_D)` are written as Hurwitz sums at level `D` (a `ZMod D` sum lemma per level, or one
  general lemma over `Finset.range D`).
- *`h = 2`*: the class mean averages two classes, so `D = 15, 20, 24, …` give products of two
  `|η|` values; the theta route could separate them.

### 8.29 Chowla–Selberg in Gamma form for every imaginary quadratic field; the nine fields of class number one (6 Dec 2026)

The owner asked for all class-number-one fields and then the genus-two cases, to check our own
libraries first, and pointed to our Epstein work. That work did the step that §8.28 left per
level: S42 had already written `ζ_K` as a sum over ideal classes of S41's continued Epstein zeta
functions, and every one of them is `−1` at `s = 0`. So `L(0, χ_K) = 2h/w` holds for every
imaginary quadratic field, with no Gauss sum and no root number, and the Gamma side of
Chowla–Selberg follows in general.

**Library check (6 Dec 2026).** Own corpus first: S41/EpsteinFE (`epsteinCont`,
`eq_of_ofReal_gt`), S42/ClassZeta (`partialZeta`, `dedekindZeta_eq_sum_partialZeta`,
`exists_classRep`, `differentiableAt_partialZeta`), Zeros/EisensteinFE and EisensteinValues
(`eisensteinCont_zero`, `L(0, χ₋₃)`, `L(0, χ₋₄)`), S56/Period27 (`Γ(1/3)Γ(2/3)`),
S73/EtaSqrtTwoLerch (the logarithmic functional equation, `ne_one_of_odd`, `eta_I_mul`). Tau Ceti:
`ChowlaSelberg` (class mean; its `ζ_K`–Epstein identity `sum_rpow_mul_epsteinZeta_eq` is
private), `Quadratic/DedekindZeta` (`dedekindZeta_eq_riemannZeta_mul_LFunction`),
`BinaryQuadraticForm/Ideal/ClassNumber` (`classNumber_eq_card_primitiveReducedForms_of_discr_eq`),
`Quadratic/Model` (integral models and their complex images), `Quadratic/Units`
(`torsionOrder_eq_of_finrank_eq_two`), `RayClass/Basic` (`oneEquivClassGroup`),
`LegendreSymbol/KroneckerSymbol`. Listing for the absence of `η` values: `grep -rln logPeriod` in
Tau Ceti gives only `ChowlaSelberg.lean`, `ThetaLift/SlopeLedger.lean` and
`DedekindEta/LimitFormula.lean`; in tau-track only S73/EtaSqrtTwo* (6 Dec 2026).

**Done (Lean, standard axioms).** `S73/ChowlaSelbergGamma.lean`:
- `LFunction_zero_eq_sum`, `hasDerivAt_LFunction_zero`: for a non-trivial character `χ` mod
  `N`, `L(0, χ) = −(1/N) Σ_j χ(j) j` and `L′(0, χ) = −log N · L(0, χ) + Σ_j χ(j) log Γ(j/N)`
  (Lerch at every level; `sum_zmod_val` turns `ZMod N` sums into sums over `0 ≤ a < N`).
- `epsteinCont_zero`, `LFunction_χK_zero`: **`L(0, χ_K) = 2h/w`** for every imaginary quadratic
  field, by the identity theorem on `ℂ ∖ {1}` between `Σ_C partialZeta(J_C)` and `ζ · L(·, χ_K)`.
- `classNumber_eq_sum`: **`h = −(w/2D) Σ_j χ_K(j) j`**.
- `chowlaSelberg_gamma`: for points `τ_C` with `ℤ + ℤτ_C` homothetic to an ideal of each class,
  `(1/h) Σ_C log(4π Im τ_C |η(τ_C)|⁴) = −½ log D + (w/2h) Σ_{0<a<D} (d_K/a) log Γ(a/D)`.
- `logPeriod_of_classNumber_eq_one`, `eta_pow_four_of_classNumber_eq_one`: for `h = 1`,
  `4π Im z |η(z)|⁴ = D^{−1/2} (Π_{0<a<D} Γ(a/D)^{(d_K/a)})^{w/2}`.

`S73/ChowlaSelbergHeegner.lean`:
- `image_one_eq_span_half`, `image_one_eq_span`: the distinguished embedding sends `𝓞_K` onto
  `ℤ + ℤ(1 + √d)/2` or `ℤ + ℤ√d`.
- `classNumber_eq_one_of`: `h = 1` from one primitive reduced form, by `decide +kernel` (under a
  second for `D = 163`, whose only reduced form is `x² + xy + 41y²`).
- `eta_3`, `eta_4`, `eta_7`, `eta_8`, `eta_11`, `eta_19`, `eta_43`, `eta_67`, `eta_163`: the
  values at `ρ`, `i`, `(1 + i√7)/2`, `i√2`, …, `(1 + i√163)/2`. For example
  `4π(√163/2)|η((1 + i√163)/2)|⁴ = 163^{−1/2} Π_{0<a<163} Γ(a/163)^{(−163/a)}`.
- `norm_eta_I_pow_four`, `eta_I`, `norm_eta_rho_pow_four`: `η(i) = Γ(1/4)/(2π^{3/4})` exactly,
  and `|η(ρ)|⁴ = √3 Γ(1/3)⁶/(16π⁴)`.

**Script** (`[script]`, mpmath at 40 digits). Both sides of the `h = 1` formula agree to 20 digits
at all nine `D`; `−(1/D) Σ (−D/a) a = 2/w` in each case.

**Reading.**
- *The Epstein value at `0` is the class number formula.* Each class contributes
  `N(J)^0/w · Z_J(0) = −1/w`; the sum is `−h/w`, and `ζ(0) = −1/2` turns it into
  `L(0, χ) = 2h/w`. This is the same `E*(z, 0) = −1` that gave `L(0, χ₋₃)` and `L(0, χ₋₄)` in
  Zeros/EisensteinValues, now read once for all fields.
- *Nothing per-level is left.* With `L(0) = 2h/w` known, Lerch at level `D` is general; the
  per-field input is only the lattice of `𝓞_K` and a count of reduced forms.
- *`D = 8` a third time.* `eta_8` is `η(√−2)` again, now a corollary of the general theorem
  (§8.26 theta-AGM, §8.28 Lerch at level eight).

**Links that reached classical results.**
- `L(0, χ_K) = 2h/w` and `h = −(w/2D) Σ χ(a) a`: Dirichlet's class number formula at `s = 0`
  (Dirichlet 1839 `[memory]`), here from the Epstein side.
- The Gamma formula: Chowla and Selberg (PNAS 35 (1949); J. reine angew. Math. 227 (1967))
  `[memory]`, with Lerch's `∂ₛζ(0, a) = log Γ(a) − ½ log 2π` (1897 `[memory]`).
- The nine fields: Heegner (1952), Baker (1966), Stark (1967) `[memory]` for the completeness of
  the list, which is not used.
- `η(i) = Γ(1/4)/(2π^{3/4})` and `|η(ρ)| = 3^{1/8}Γ(1/3)^{3/2}/(2π)`: the classical values
  `[memory]`.

**Not done.**
- The phase of `η` at `(1 + i√D)/2`: only `|η|` is stated (`η(τ + 1) = e^{πi/12} η(τ)`).
- `h ≥ 2`: `chowlaSelberg_gamma` gives the mean over classes; separating the classes needs more
  (the theta route, or Hecke characters of the class group, S42's `classL`).

**Next.** The genus-two cases `m = 5, 6, 7, 15` (§8.20's third proposal), this batch's second
part.

### 8.30 Hayashida–Nishi at `m = 5, 6, 7, 15`: two genus-two curves and two exceptions (6 Dec 2026)

The second part of the owner's request ("all h=1 and then the genus 2 cases"), §8.20's third
proposal. For `E` with complex multiplication by the maximal order `O` of `ℚ(√−m)`, `E × E` is the
Jacobian of a smooth genus-two curve exactly when `m ∉ {1, 3, 7, 15}` (Hayashida–Nishi 1965
`[memory]`). §8.19 did `m = 2`. Here the class-number-two fields `m = 5, 6, 15`, where a second
elliptic curve `E_𝔞 = ℂ/𝔞` lives on `E × E`, and the two exceptions `m = 7, 15`, whose maximal
orders `ℤ[(1 + √−m)/2]` are not a `Zsqrtd`.

**Library check (6 Dec 2026).** Own corpus first: S73/GenusTwoCurve (`hermD`, the shear, swap and
sign, `nsClassD`, `curveClassD_eq`, `pfPair_nsClassD_curveClassD`, the descent
`exists_isUnit_hermD_eq`), S73/PrincipalPolarisation (`exists_sq_le`), S41/SymplecticOrthogonal
(`pf`, `pfPair`, `act`). `git grep` of tau-track and of morley-smith-formal at `origin/main`:
`QuadraticAlgebra ℤ` occurs only in S48/HeegnerPoints, S56/RungMultiplicativeRho and
Zeta12/MixedSignLocal, for other rings and with no Hermitian forms; Minkowski's theorem
(`exists_ne_zero_mem_lattice…`) is used nowhere. Mathlib: `QuadraticAlgebra ℤ a b` (`ω² = a + bω`,
`star`, `norm`, `trace`), `exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`,
`InnerProductSpace.volume_ball_of_dim_even`, `ZSpan.fundamentalDomain_ae_parallelepiped`,
`OrthonormalBasis.volume_parallelepiped`, `Ideal.exists_le_maximal`, `Ideal.mem_span_pair`.

**Script** (`[script]`). Unimodular positive definite forms `(α, β, φ)` with `α ≤ 5`, `β ≤ 8` and
`φ` in a box, tested for a curve of degree one from `E` (a vector of `O²` with value `1`) or from
`E_𝔞` (a vector of `𝔞²` with value `N(𝔞)`): `m = 5`, 12 of 33 forms have none; `m = 6`, 12 of 27;
`m = 7`, 0 of 47; `m = 15`, 0 of 35. At `m = 15` the form `(4, 4, √−15)` has no vector of value
`1` in `O²`, and the vector `(−2, −ω) ∈ 𝔞²` has value `2`.

**What is proved** (Lean, standard axioms; `S73/HayashidaNishi.lean`,
`S73/HayashidaNishiFifteen.lean`):
- *`m = 6`.* `L₆ = [[2, 1 − √−6], [1 + √−6, 4]]`, `pf_L₆`: `L₆² = 2`.
  `pfPair_L₆_curveClassD_even`: `L₆ · C` is even for every curve `z ↦ (pz, qz)` from `E`;
  `pfPair_L₆_curveClassD_ne_two`: for `p, q ∈ 𝔞 = (2, √−6)` the value is `≡ 0 (mod 4)`. So no
  elliptic curve meets `L₆` once.
- *`m = 5`.* `L₅ = [[2, −√−5], [√−5, 3]]`. `two_mul_pfPair_L₅`:
  `2 L₅ · C = (2 Re q + 5 Im p)² + 5 (2 Im q − Re p)² + N(p)`; from it
  `pfPair_L₅_curveClassD_ne_one` and, for `p, q ∈ 𝔞 = (2, 1 + √−5)`,
  `pfPair_L₅_curveClassD_ne_two`.
- `not_act_realifyD_L₅`, `not_act_realifyD_L₆`: no endomorphism carries them to the product
  polarisation, since the `(0, 0)` entry of `g H gᴴ` is the degree of the curve `(−g₀₁, g₀₀)`
  (`re_mul_hermD_mul_conjTranspose`).
- *The maximal order.* Over `ℤ[ω]`, `ω² = a + bω`: `herm`, `shear_herm` (`φ ↦ φ + αt`,
  `β ↦ β + αN(t) + Tr(φt̄)`), `swap_herm`; the geometry of §8.19 in the basis
  `(1, 0), (ω, 0), (0, 1), (0, ω)`: `nsClassQ α β ψ = (α, aψ₂, ψ₁ + bψ₂, −ψ₁, −ψ₂, β)`,
  `curveClassQ_eq`, `act_realifyQ_nsClassQ`, `pfPair_nsClassQ_curveClassQ`
  (`L · C = αN(q) + βN(p) − Tr(φpq̄)`), and `act_omegaQ_iff`: the Néron–Severi lattice is the
  `N(ω) = −a` eigenspace of `ω ∧ ω`.
- *`m = 7`.* `exists_isUnit_herm_eq_one`: every unimodular positive definite form over
  `O₇ = ℤ[(1 + √−7)/2]` is `GL₂(O₇)`-equivalent to `1`; `principal_polarisation_seven`: every
  principal polarisation of `E × E` is the product one up to an automorphism.
- *`m = 15`.* `exists_deg_le_three`: some curve `(p, q) ≠ 0` has `L · C ≤ 3`;
  `degree_one_fifteen` and `principal_polarisation_fifteen`: some elliptic curve meets `L` once,
  from `E` or from `E_𝔞` through `𝔞 = (2, ω)`, `𝔞̄ = (2, 1 − ω)` or `𝔭₃ = (3, 1 + ω)`;
  `second_product_fifteen`: `(4, 4, √−15)` has no curve of degree one from `E` and one from `E_𝔞`.

**The proof at `m = 15`.**
1. `four_mul_deg`: `4α · deg(p, q) = 4N(αq − φp) + 4N(p)`, four squares in the coordinates.
2. Minkowski in `ℝ⁴`: the ellipsoid `deg < 7/2` is the preimage of the unit ball under a map of
   determinant `15/49`, of volume `(49/15)(π²/2) > 16`, so it holds a non-zero point of `ℤ⁴`.
3. The content `I = (p, q)`. If `I = O`, Bézout `cp + dq = 1` makes `(p, q)` the first row of
   `[[q, −p], [c, d]] ∈ SL₂(O)`: degree `3` would need `3β − N(φ) = 1`, impossible as
   `N ≢ 2 (mod 3)`; degree `2` forces `φ ≡ 1 (mod 2)`, and the shear to `φ = 1` leaves `β = 1`, a
   curve of degree one. If `I ⊆ 𝔪` maximal, `deg ∈ 𝔪` (`intCast_deg_mem`: in `O`,
   `deg = αqq̄ + βpp̄ − (φpq̄ + φ̄p̄q)`), so the residue field has characteristic `2` or `3`: there `ω(ω − 1) = 0`, so `𝔪 = 𝔞` or `𝔞̄`, or `(ω + 1)² = 0`, so `𝔪 = 𝔭₃`.

**Reading.**
- *Two elliptic curves.* For `h = 2` the curves on `E × E` are `E` and `E_𝔞`: a curve is
  `ℂv ∩ O²`, an `O`-module of rank one `[hand]`. A curve isomorphic to `E_𝔟` is a vector of
  `𝔟̄²`, and its degree is the value divided by `N(𝔟)`. The Jacobian test of §8.19 has to be run
  on both lattices; at `m = 6` it is parity twice (`mod 2` on `O²`, `mod 4` on `𝔞²`).
- *Why `m = 7` is one class.* After rounding, `16 N(φ) ≤ 11α²` (the maximal order of `ℚ(√−7)` is
  Euclidean), so `α² ≤ αβ = 1 + N(φ)` forces `α = 1`. The reduction of §8.19 closes with no second
  class: only the product.
- *Why `m = 15` needs Minkowski.* `O₁₅` is not a principal ideal domain; `GL₂(O₁₅)` has two cusps,
  one for each ideal class, and a form near the second cusp has every value on a basis vector
  large. Shears and swaps cannot bring it down. A short vector of all of `O²` exists by
  Minkowski, and its content says which cusp it belongs to: a coprime vector is a basis vector, a
  non-coprime one is a curve from `E_𝔞`.
- *The second product.* `𝔞 ⊕ 𝔞 ≅ O ⊕ 𝔞² ≅ O²` because `𝔞² = (ω)`, so `E_𝔞 × E_𝔞 ≅ E × E`; its
  product polarisation is `(4, 4, √−15)` `[hand]`, the form of `second_product_fifteen`. At
  `m = 15` the principal polarisations are the two products `[hand]`, and neither is a
  Jacobian.
- *The four curves at every `m`.* §8.19's reading of the four curves `E × 0`, `0 × E`, `Δ`, `Γ`
  as the Néron–Severi lattice carries over: `nsClassQ` is `Herm₂(O)` in Plücker coordinates for
  any quadratic order, and every statement here is about the pairing of one class with curves.

**Links that reached classical results.**
- The list `m ∉ {1, 3, 7, 15}` and its exceptions: Hayashida and Nishi (J. Math. Soc. Japan 17,
  1965) `[memory]`; here `m = 5, 6` (existence) and `m = 7, 15` (non-existence) in Lean.
- The test `L · C = 1`: Weil's theorem that a principally polarised abelian surface is a product
  of elliptic curves or a Jacobian (1957) `[memory]`.
- Minkowski's convex body theorem (1896) `[memory]`, through Mathlib. The bound `deg ≤ 3` is the
  ball; Hermite's constant `γ₄ = √2` (Korkine–Zolotarev) would give `≤ 2`, and the case `3` is
  removed by the prime `𝔭₃` instead.
- Two cusps for class number two: Bianchi's groups `[memory]`.

**Not done.**
- Weil's theorem and Torelli are `[memory]`; the reduction from all curves to `E` and `E_𝔞` is
  `[hand]`.
- The number of genus-two curves for `m = 5, 6` (how many classes have no curve of degree one) is
  `[script]` only in a box, not a classification.
- Equations of the curves for `m = 5, 6`, and their period matrices and `χ₁₀` as in §8.20.

**Next.**
- The period matrices of `L₅` and `L₆` and the stabilisers, as §8.20–§8.21 did for `L₂`.
- The class count for `m = 5, 6` in Lean: the descent of §8.19 with the Minkowski step of this
  section where shears stall.

**Handover (6 Dec 2026).** The genus-two/CM strand (§8.18–§8.30 and the S73 files `PrincipalPolarisation`,
`GenusTwoCurve`, `Bolza*`, `ChowlaSelberg*`, `EtaSqrtTwo*`, `SingularK`, `HayashidaNishi*`)
now belongs to the main session (S74/S76); its continuations go in a main-session folder, not `S73/`.
S73 continues on the fluid side (§2, §4, §5, §8.5 stages 2, 5, 6).

## 9. Round 5: the fluid programme (6 Dec 2026)

From 6 Dec 2026 this session works only on the fluid side (handover under §8.30). The main session's
suggested order, to be changed if the mathematics says so:

- **F1.** Stage (c)(i): the moment blow-up time is an abscissa crossing (§9.1).
- **F2.** The infinite dyadic model, the blocked target of §4: positive data in a weighted `ℓ²`, energy
  non-increasing, the moment inequality, finite-time blow-up through `lifespan_le_of_riccati`; then
  Cheskidov's viscous model if it follows. Our own route (`D_log`, Leibniz, §5 (ii)) where it helps.
- **F3.** Stage (a): `⟨B(u,u), u⟩ = 0` for divergence-free Galerkin truncations on `T³`.
- **F4.** §8.5 stages 2, 5, 6: the stereographic Hopfion, Ghys's linking numbers against `Φ`,
  helicity against linking.
- §5 (iii), log-periodic poles of a discretely self-similar *blow-up* profile, stays a modelling target
  after F2. The stationary case is in §9.1.

### 9.1 F1: moment blow-up is an abscissa crossing (6 Dec 2026)

**Library check.** `grep -rn abscissa` over `tau-track`, `docs`, `scripts` and `morley-smith-formal`
at `origin/main`: only L-series of modular forms and Hecke characters (`RankinSelberg/`, `S62/`, `S75/`,
`CauchyDirichlet/LogDerivation`), nothing on shells or moments; `shell|dyadic|navier` at
`morley-smith-formal` `origin/main`: only `SilentShells` (sums of three squares), unrelated. octo: Mathlib's
`LSeries.abscissaOfAbsConv`, `Function.Injective.summable_iff`, `Antitone.countable_not_continuousAt`;
no general Dirichlet series with real frequencies in Mathlib, so the shells are placed on the integers
`λ^j` (integer `λ ≥ 2`).

**Lean** (`S73/ShellAbscissa.lean`, standard axioms). Shell energies `e_j ≥ 0`, moments
`M_s = ∑ λ^{2sj} e_j ∈ [0, ∞]`, coefficients `shellCoeff λ e` = `e_j` at `n = λ^j`, zero elsewhere.
- `LSeries_shellCoeff`: `L(shellCoeff, −2s) = ∑ λ^{2sj} e_j`; `LSeries_shellCoeff_zero`: the value at
  `s = 0` is the energy; `moment_toReal`: a finite moment is the real value of the L-series.
- `moment_lt_top_iff`: `M_s < ∞ ⇔ LSeriesSummable (shellCoeff) (−2s)`.
- `moment_eq_top_of_lt_abscissa`, `moment_lt_top_of_abscissa_lt`: with `A = abscissaOfAbsConv` and
  `σ = −A/2`, every moment above `σ` is infinite and every moment below it finite.
- For `e(t)`: `blowupTime s` (first `t` with `M_s = ∞`) and `crossingTime s` (first `t` with
  `σ(t) < s`), in `EReal`, `⊤` if never. `crossingTime_le_blowupTime`, `blowupTime_le_crossingTime`:
  `crossingTime s' ≤ blowupTime s ≤ crossingTime s` for `s < s'`; both antitone in `s`;
  `blowupTime_eq_of_continuousAt`; **`countable_blowupTime_ne`: blow-up time = crossing time for all but
  countably many `s`.** The countable set is where `σ(t)` sits on `s` (the boundary case is a property
  of the series, not of the time, e.g. `e_j = λ^{−2σj}/j²`).
- The constant-flux fixed point `a_j = cλ^{−j/3}` of the forced dyadic model (reusing `DyadicShell.flux`):
  `flux_fixedPoint` (`c³λ^{−1/3}` at every shell), `field_fixedPoint` (inflow = outflow at every
  `j ≥ 1`), `moment_fixedPoint_lt_top_iff` (`M_s < ∞ ⇔ s < 1/3`), `abscissa_fixedPoint` (`A = −2/3`,
  `σ = 1/3`), `LSeries_fixedPoint` (`M(s) = c²/(1 − λ^{2s − 2/3})` for `Re s < 1/3`),
  `cpow_eq_one_iff_poles` (the denominator vanishes exactly at `s ∈ 1/3 + (πi/log λ)ℤ`).

**Reading.**
- One function of time, `σ(t)`, carries the blow-up times of every moment at once: the regularity
  index of the flow. Finite energy is `σ(t) ≥ 0`; blow-up of the enstrophy is `σ` reaching `1`.
- The fixed point sits at `σ = 1/3`: Onsager's exponent, the classical threshold for energy
  conservation in this model (Cheskidov–Friedlander–Pavlović). Its moment function continues past the
  abscissa with a vertical line of poles `1/3 + πik/log λ`: the complex exponents behind log-periodic
  oscillations. In the `w = −2s` variable of §2 (c), the spacing is `2π/log λ`, as written there; in
  `s` it is `π/log λ`.

**§5 test.** Item (i) holds, and it is honest to say that the crossing theorem itself is a general fact
about Dirichlet series with non-negative coefficients: here the language mostly renames sums. What it
adds is the continuation: past the abscissa, physical space has only `M_s = ∞`, while the series keeps
a meromorphic function whose poles (the complex scaling exponents) are the data of a self-similar
profile. That is (iii), and it is where §5's criterion will be decided after F2.

**Links to classical results.** Mathlib's abscissa of absolute convergence (Landau, Hardy–Riesz); the
countable-discontinuity theorem for monotone functions (Froda); the fixed point and the exponent `1/3`
(Desnyansky–Novikov, Katz–Pavlović, Cheskidov–Friedlander–Pavlović); the vertical lines of poles are
the complex dimensions of self-similar fractal strings (Lapidus–van Frankenhuijsen) and the complex
exponents of discrete scale invariance (Sornette). Our link: the dyadic model's moments are an L-series
on `{λ^j}`, so its regularity index is an abscissa and its self-similar profiles have complex dimensions.

**Next.** F2.

### 9.2 F2: the infinite dyadic model blows up (6 Dec 2026)

**Library check.** Corpus: only `S73/DyadicShell` (truncated model, `lifespan_le_of_riccati`);
TauCeti `Analysis/ODE/Gronwall/Power` has lifespan *lower* bounds only (§1). octo/grep: Mathlib's
`hasDerivAt_tsum_of_isPreconnected` (termwise differentiation on an open interval),
`Finset.sq_sum_div_le_sum_sq_div` (Cauchy–Schwarz in Sedrakyan's form),
`image_le_of_deriv_right_lt_deriv_boundary` (ODE comparison). Literature (web, 6 Dec 2026):
Katz–Pavlović 2005 (blow-up; viscous for `α < 1/4`), Kiselev–Zlatoš 2005 (every non-zero datum,
no positivity), Waleffe 2006, Cheskidov 2008 (viscous `α < 1/3`), Jeong–Li 2014 (`H^{1/3+δ}`).

**Script** `[script]` (`scripts/numerics/s73_dyadic_riccati.py`, calibration only): `λ = 2`,
`q = 2^{1/4}`, `a(0) = e₀`; truncations `N = 20, 30, 40` all put energy on the top three shells at
`t ≈ 1.70`, independent of `N` (blow-up of the infinite model), well inside the proved bound
`T* ≈ 13.0`.

**Lean** (`S73/DyadicBlowup.lean`, `S73/DyadicViscous.lean`, standard axioms). Weights `1 < q < λ`,
`ρ > 0`, `qλρ² < 1` (Sobolev reading `q = λ^β`, `ρ = λ^{−s}`, `0 < β < 1`, `s > (β + 1)/2`);
a *regular solution* on `(t₀, T)` solves the infinite system with `|a_j(t)| ≤ Kρ^j`.
- `tsum_field`: `H' = ∑ q^j F_j = qS − X` for `H = ∑ q^j a_j`, `S = ∑ (qλ)^j a_j²`,
  `X = ∑ (qλ)^j a_j a_{j+1}`: the inflow sum is the outflow sum shifted by one shell.
- `cross_le`: `X ≤ S` (`2a_ja_{j+1} ≤ a_j² + a_{j+1}²` and `qλ ≥ 1`), so `H' ≥ (q − 1) S`.
- `sq_moment_le`: `(1 − q/λ) H² ≤ S`, Cauchy–Schwarz against `∑ (q/λ)^j` (`sq_tsum_le`, through
  partial sums).
- `riccati_ineq`, `hasDerivAt_moment`, **`lifespan_le`**: `T ≤ 1/((q − 1)(1 − q/λ) H(0))` for every
  regular solution with `H(0) > 0`; `moment_pos`: non-negative non-zero data have `H(0) > 0`.
- `tsum_mul_field`, `hasDerivAt_energy`, **`energy_const`**: the energy `∑ a_j²` is constant along a
  regular solution (the flux telescopes to zero at infinity). The blow-up is the cascade, not growth.
- Viscous model `a_j' = F_j − νκ^ja_j`: `riccati_visc` (`cH² − D ≤ H'`,
  `c = (q − 1)(1 − q/λ)/2`, `D = ν²/(2(q − 1)(1 − qκ²/λ))`), `lifespan_le_of_riccati_sub` (Riccati
  with a constant, via Mathlib's ODE comparison), **`lifespan_le_visc`**: if `qκ² < λ` and
  `cH(0)² > 2D`, then `T ≤ 4/((q − 1)(1 − q/λ) H(0))`. With `κ = λ^{2α}` the condition is
  `β + 4α < 1`: Katz–Pavlović's range `α < 1/4` for large data; Cheskidov's `α < 1/3` is not reached.
- `weights_witness`, `viscWeights_witness`: the weight hypotheses hold (`λ = 4`, `q = 2`, `ρ = 1/4`,
  `κ = 1`).

**Not formalised.** Local existence of regular solutions (classical: Katz–Pavlović for `H^s`; for
geometric decay, an abstract Cauchy–Kovalevskaya argument). Done for the inviscid model in round
12, §16.2 (`blowup`). The theorems are a priori bounds on the
lifespan of any regular solution; the decay class `|a_j| ≤ Kρ^j` must blow up before `T*`, so does
every `H^s` norm with `s > (β + 1)/2`. Weak solutions past the blow-up, and their anomalous energy
loss (Cheskidov–Friedlander–Pavlović), are not touched.

**Reading.**
- No positivity is needed: `H' ≥ (q − 1)S ≥ 0` for every regular solution, as in Kiselev–Zlatoš;
  the sign of the data only decides whether `H(0) > 0`.
- In the Dirichlet language of §9.1, `H` is the shell series of `a` (not of `a²`) at `w = −β`, `S` the
  shell series of `a²` at `w = −(β + 1)`, and the Cauchy–Schwarz constant
  `(1 − q/λ)⁻¹ = (1 − λ^{β−1})⁻¹` is the Euler factor at `λ` at the point `1 − β`. The lifespan reads
  `T* = (1 − λ^{β−1})⁻¹ / ((λ^β − 1) H_β(0))`.
- The engine is the shift `j ↦ j + 1`, which multiplies a shell series by `λ^{−w}`: the transport of
  energy one shell up. §5 (ii) asked for a `D_log` Leibniz rule; what the proof uses is the shift, the
  Frobenius-like operator of the shell series, not the derivation.

**§5 test.** The Riccati inequality here comes from three shell series (the linear moment, the
weighted energy, the Euler factor) and one shift; nothing in it needs the Dirichlet language, but
the language names the constant. (ii) is answered by "shift, not derivation". The decision on §5 stays
with (iii).

**Links to classical results.** Katz–Pavlović (2005), Kiselev–Zlatoš (2005), Waleffe (2006),
Cheskidov (2008), Jeong–Li (2014); Mathlib's termwise differentiation, Sedrakyan's inequality and ODE
comparison. Our link: the lifespan constant is an Euler factor of the shell series, and the driving
operator is the shift `λ^{−w}`.

**Next.** F3 (Galerkin energy identity on `T³`), then F4.

### 9.3 F3: Galerkin truncations on `T³` are energy-neutral (6 Dec 2026)

**Library check.** `grep -rn "navier\|galerkin"` over `tau-track/TauTrack`: nothing. Mathlib:
`Finset.sum_involution`, `HasDerivAt.norm_sq`, `Complex.inner`; no Navier–Stokes or Galerkin
system (§1). TauCeti's Sobolev files are for whole space and are not needed for finite sums.

**Lean** (`S73/GalerkinEnergy.lean`, standard axioms). Modes `S ⊆ ℤ³` (a `Finset`), coefficients
`û_k ∈ ℂ³`; `IsGalerkinField`: supported in `S`, real (`û_{−k} = conj û_k`), divergence free
(`k · û_k = 0`).
- `nonlin`: `B_k = ∑_{p ∈ S} i (û_p · (k − p)) û_{k−p}`, the Fourier coefficient of `(u·∇)u`.
- `pair_nonlin_eq`, `tri_add_tri`, `sum_tri_eq_zero`, **`pair_nonlin_eq_zero`**: `⟨B(u,u), u⟩ = 0`.
  The pairing is a sum of triad terms `i(û_p · q)(û_q · û_r)`, `p + q + r = 0`; the involution
  `(k, p) ↦ (p − k, p)` swaps `q ↔ r`, and a term plus its partner is
  `i(û_p · (q + r))(û_q · û_r) = −i(û_p · p)(…) = 0`.
- `leray`, `dot_leray`, `pair_leray_nonlin`: the Leray projection `P_k` does not change the pairing
  with a divergence-free field.
- `galerkinField`, `GalerkinSolution`, **`hasDerivAt_energy`**: for `û_k' = −P_kB_k − ν|k|²û_k`,
  `k ∈ S`, real and divergence free along the flow, `E' = −2ν ∑_{k ∈ S} |k|²|û_k|²`.
- `shear_isGalerkinField`: the shear mode `u = (cos x₂, 0, 0)` meets the hypotheses.

**Not formalised.** That the Galerkin flow keeps reality and divergence-freeness (it does: `k · P_k = 0`
and `S = −S`), existence of the Galerkin solution (a finite ODE, Picard–Lindelöf), and the passage
`S ↑ ℤ³` to Leray–Hopf weak solutions with the energy *inequality*.

**Reading.** The dyadic model of §4 and §9.2 is the caricature in which each triad is replaced by
nearest-neighbour shells `(j − 1, j, j + 1)`; `DyadicShell.sum_mul_field_eq_zero` (telescoping flux) is
the shell version of `sum_tri_eq_zero` (cancelling triads). In both, the nonlinearity only moves
energy; what can blow up is where it goes.

**Links to classical results.** Leray (1934) for the energy identity; the triad decomposition and
detailed conservation per triad are classical in turbulence theory (Kraichnan). Our link: the same
cancellation is a `Finset.sum_involution` on triads, and the shell model's telescoping is its
nearest-neighbour shadow.

**Next.** F4 (§9.4).

### 9.4 F4: the stereographic Hopfion, modular knots, helicity against linking (6 Dec 2026)

**Library check (6 Dec 2026).** Octo (Mathlib) for the Hopf field, helicity, the Gauss linking
integral, `s(1, c)` and Rademacher's function: nothing relevant. `grep -rli` over TauCeti and
Mathlib for `helicity`, `Hopfion`, `Kamchatnov`, `linkingNumber`: no files. The `Ghys` hits are
his rotation-number results, and the `Rademacher` hits are the differentiability theorem and
references in the Dedekind-sum files. TauCeti supplies `IsSolenoidalOn` (weak divergence zero),
`ContDiffOn.isSolenoidalOn_iff` (for `C¹` fields: trace of the derivative), `dedekindSum` with
reciprocity `dedekindSum_add_dedekindSum`, and `stereographic'` (topological only). Corpus:
`S54/Rademacher.lean` (`rademacherPhi`; the same `Φ` is public as
`EtaQuotients/RademacherPhi.lean`), `S73/HopfFlow.lean` (the flow, the trefoil orbit); Ghys is
cited in ROADMAP S30(h), with no computation.

**Stage 2, Lean** (`S73/Hopfion.lean`, standard axioms). The divergence is computed for a family.
In a real inner product space `E` of dimension `d`, take `n ∈ E` and `J` linear with `⟨x, Jx⟩ = 0`.
Put `w(x) = (1 − |x|²) n + 2Jx + 2⟨n, x⟩x` and `u_k = w/(1 + |x|²)^k`.
- `trace_fderiv_poly`: `div w = 2d⟨n, x⟩`. `inner_poly_self`: `⟨x, w(x)⟩ = (1 + |x|²)⟨n, x⟩`.
- **`trace_fderiv_field`: `div u_k = 2(d − k)⟨n, x⟩/(1 + |x|²)^k`.**
- `isSolenoidalOn_field`: `u_d` is divergence free in TauCeti's sense, for every additive Haar
  measure. `trace_fderiv_field_eq_zero_iff`: for `n ≠ 0`, `k = d` is the only exponent.
- In `ℝ³` (`R3 = EuclideanSpace ℝ (Fin 3)`, `n = e₃`, `J = e₃ × ·`): `hopfion_apply` gives
  Kamchatnov's field in coordinates, **`isSolenoidalOn_hopfion`** proves it divergence free, and
  `trace_fderiv_field_two` gives `div = 2x₃/(1 + r²)²` for exponent 2 (the §8.2(d) remark).
  `norm_sq_poly`: `|w| = 1 + r²`.
- **`hasDerivAt_stereo_flow`**: with `σ(z, w) = (Re z, Im z, Re w)/(1 − Im w)` and `|v| = 1`, the
  curve `s ↦ σ(φ_s v)` (`HopfFlow.flow 1 1`) has velocity `½ w(σ(φ_t v))` wherever it avoids the
  pole. The projected Hopf fibres are integral curves of `½w`, so streamlines of `u` up to
  reparametrisation.

Reading: `k = d` is the conformal weight. The Jacobian of stereographic projection to `ℝ³` is
`(2/(1 + r²))³`, and the flux form of the Hopf field pushes forward to `4 i_u dx³`. In dimension
`d` the same formula would give `u_d`. Only `ℝ³` carries the Hopf field itself.

**Stage 6, script** (`scripts/numerics/s73_hopfion_helicity.py`, exact sympy, asserted).
- `A = w/(4(1 + r²)²)` satisfies `curl A = u`. So the exponent-2 field is four times the vector
  potential of the exponent-3 field. On `S³`, `curl X = 2X`.
- Magnetic helicity `∫ A · u = π²/16`, where `A · u = 1/(4(1 + r²)³)` by `|w| = 1 + r²`.
- Flux of `u` through the half-plane `{y = 0, x > 0}`, a Seifert surface of the streamline on the
  `z`-axis, crossed once by every other streamline: `Φ = π/4`. So **`∫ A · u = Φ² · lk` with
  `lk = 1`**: Moffatt (1969) for flux tubes, Arnold (1974) for the continuous form.
- The linking number of two projected fibres is computed exactly as `+1` (one upward crossing of
  the unit disc). The Gauss integral gives `1.000004`, printed and not asserted.
- Kinetic helicity: `u · ω = 4/(1 + r²)⁵` (`4` at the origin) and `∫ u · ω = 5π²/16`. It measures
  the vortex lines, not the streamlines (correction to §8.2(d)). `ω × u ≠ 0`, as §8.2(d) says.

**Stage 5, script** (`scripts/numerics/s73_ghys_linking.py`). A unimodular lattice `gℤ²` maps to
`(G₄, G₆)` up to positive constants, i.e. to `(ω₁⁻⁴E₄(τ), ω₁⁻⁶E₆(τ))`. Weighted rescaling
`(s⁴a, s⁶b)` puts it on `S³`, off the trefoil `a³ = b²` (`HopfFlow.disc_orbit`). The closed
geodesic of a hyperbolic `A = PDP⁻¹` is `t ↦ diag(e^{t/2}, e^{−t/2})P⁻¹`, `t ∈ [0, 2 log λ]`.
- Exact, asserted: Rademacher's `Ψ(A) = Φ(A) − 3 sgn(c(a + d))` equals `#L − #R` on all 494
  positive words in `L = T`, `R = (1 0; 1 1)` of length 2–8 that use both letters.
- Floats, printed: on eleven words the winding of `arg Δ` along the knot (the intersection number
  with the Milnor fibre, a Seifert surface of the trefoil) equals `Ψ` to four decimals. The Gauss
  linking integral in `S³` agrees to `10⁻²` or better wherever the knot stays at least `10⁻⁴` from the
  trefoil. For `L⁴R` and `LR⁵` it comes within `10⁻⁵`: these knots enter deep into the cusp, which
  in `S³` is a thin tube around the trefoil, and uniform sampling cannot resolve the integral there.
  With our orientations (`t` increasing; trefoil `θ ↦ (ρ²e^{2iθ}, ρ³e^{3iθ})`), `lk = +Ψ`.

**Stage 5, Lean** (`S73/ModularKnots.lean`, standard axioms).
- `rademacherPsi`.
- `dedekindSum_one_left`: `s(1, m) = (m − 1)(m − 2)/(12m)`, from TauCeti's reciprocity law and
  `s(m, 1) = 0`.
- `coe_T_pow_mul_R_pow`: `LⁿRᵐ = (1 + nm, n; m, 1)`.
- **`rademacherPsi_T_pow_mul_R_pow`, `rademacherPsi_R_pow_mul_T_pow`: `Ψ(LⁿRᵐ) = Ψ(RᵐLⁿ) = n − m`**
  for `m ≥ 1`.

**Not formalised.** `SL(2, ℤ)\SL(2, ℝ) ≅ S³ ∖ trefoil`, linking numbers, and Ghys's theorem itself.
`Ψ` on longer words, which needs Rademacher's exact cocycle `Φ(AB) = Φ(A) + Φ(B) − 3 sgn(c_A c_B c_AB)`
(`[script]` in S54; the corpus has it mod 12). `curl A = u` and the helicity integrals are exact
in sympy, not in Lean.

**Links to classical results.** Our links reached:
- Kamchatnov's Hopfion (1982), as the exponent `k = d` of the family `u_k`;
- Moffatt's and Arnold's helicity–linking theorem, as `∫ A · u = Φ²`, with the vector potential
  read off the round `S³` (`curl X = 2X`);
- Ghys's theorem (2006), lk(k_A, trefoil) = Ψ(A): numerically through `arg Δ`, the Milnor
  fibration of the cusp curve, and in Lean through the corpus's `Φ` on the two-letter words.
So the eta multiplier that S54 read as an integer (`Φ`) is a linking number in the flow on
lattices of §8.2(c).

**Next.** The modelling target §5 (iii): log-periodic poles of a discretely self-similar
profile. Also helicity conservation for the inviscid Galerkin flow (STRUCTURES 1.96, "could
parallel"), via the Lamb form `(u·∇)u = ω × u + ∇|u|²/2` and the antisymmetry of
`(ω_p × u_q) · ω_r` under `p ↔ r`. The owner chose the helicity first (6 Dec 2026): §9.5.

### 9.5 Galerkin truncations on `T³` conserve helicity (6 Dec 2026)

The owner's choice of 6 Dec 2026, relayed by the main session; §5 (iii) waits.

**Library check (6 Dec 2026).** `grep -rli helicity` over TauCeti and Mathlib: no files. Octo
(Mathlib) for "helicity conservation Galerkin truncation Euler": nothing relevant. Mathlib
supplies the cross product (`crossProduct`, `⨯₃`, `cross_apply`, `cross_cross`,
`triple_product_permutation`) and `HasDerivAt.star`. Corpus: F3's `S73/GalerkinEnergy.lean`
(`nonlin`, `leray`, `dot_leray`, `GalerkinSolution`), reused unchanged.

**Lean** (`S73/GalerkinHelicity.lean`, standard axioms). `vort k v = i k × v` is the vorticity
coefficient. The helicity is `H = ∑_{k ∈ S} Re(û_k · conj ω̂_k)`, i.e. `(2π)⁻³∫ u · ω`.
- **`transfer_eq_zero`: `∑_{k ∈ S} B_k · conj ω̂_k = 0`**, i.e. `∫ (u·∇)u · ω = 0`, for real
  divergence-free finite Fourier sums. Over the index set `S × S ∋ (k, p)`, with `q = k − p` and
  `r = −k` (`conj ω̂_k = ω̂_{−k}` by reality), the term is `i(û_p · q)(û_q · ω̂_r)`.
  1. Swap `p ↔ q`, the involution `(k, p) ↦ (k, k − p)`.
  2. **The Lamb form, term by term** (`lamb_term`, the vector triple product):
     `i(û_q · p)(û_p · ω̂_r) = (ω̂_p × û_q) · ω̂_r + i(û_p · û_q)(p · ω̂_r)`.
  3. The gradient term is odd under `p ↔ q`, since `(p + q) · ω̂_r = −r · ω̂_r = 0`
     (`gradTerm_add_swap`).
  4. The Lamb term is odd under **`p ↔ r`**, the involution `(k, p) ↦ (−p, −k)`, since
     `(a × b) · c = −(c × b) · a` (`lambTerm_add_swap`).
  The involutions run through `sum_comp_involution`: a finite sum is unchanged by an involution
  `g` when the terms `g` carries out of `S × S` vanish. That holds by support and reality.
- `transfer_leray_eq_zero`: the Leray projection changes nothing, since `k · ω̂_k = 0`.
- **`hasDerivAt_helicity`: `H' = −2ν ∑_{k ∈ S} |k|² Re(û_k · conj ω̂_k)`** along the Galerkin
  system of §9.3. The curl is self-adjoint (`dot_star_vort`), so `H' = 2 Re ∑ û_k' · conj ω̂_k`.
- **`helicity_const`: for `ν = 0` the helicity is constant.**
- Witness: `beltrami_isGalerkinField`, `helicity_beltrami`. The Beltrami mode
  `u = (sin x₃, cos x₃, 0)` on `S = {±e₃}` has `ω = u` and `H = 1`, so the law is not vacuous.

**Script** (`scripts/numerics/s73_galerkin_helicity.py`, floats printed, not asserted).
- Setting: 26 modes `0 < |k|² ≤ 3`, with a random real divergence-free start.
- `H` by Fourier equals the grid mean of `u · ω` to 12 digits.
- Under RK4 to `t = 2`, `E` drifts by `2·10⁻¹¹` and `H` by `2·10⁻¹⁰`, while energy moves between
  modes.
- Control: keeping only half of each `p ↔ q` pair in the convolution multiplies `E` by about 13
  and changes `H` by 16%.

**Not formalised.** Existence of the Galerkin solution, as in §9.3. The passage `S ↑ ℤ³`: for weak
solutions helicity conservation needs regularity (Chae 2003). The energy analogue is Onsager's
criterion (Cheskidov, Constantin, Friedlander and Shvydkoy 2008). Helicity conservation for smooth Euler
solutions is classical and not restated.

**Links to classical results.** Our links reached:
- the conservation of helicity by the Euler equations (Moreau 1961, Moffatt 1969);
- its survival under sharp Fourier truncation (Kraichnan 1973), whose per-triad form is Waleffe's
  helical decomposition (1992).
The new reading: F3's single involution `q ↔ r` gives energy. Helicity needs two involutions,
`p ↔ q` (to reach the Lamb form) and `p ↔ r` (for the triple product), after the vector triple
product identity. These are two transpositions of the triad's three slots, and so generate its
`S₃`. STRUCTURES 1.104.

**Next.** §5 (iii), the log-periodic poles, when the owner calls for it. The owner chose the
lattice round first (§10).

## 10. Round 6: Navier–Stokes on `T³` through the lattice `ℤ³` (6 Dec 2026)

The owner asked (6 Dec 2026, relayed by the main session) to model the flow through the lattice
and its "orthogonal moments", using the corpus. Modelling only, as before. On the terms: the
Fourier modes `e^{ik·x}`, `k ∈ ℤ³`, form an orthogonal basis of `L²(T³)` (Parseval), and the
moments are the spectral (Sobolev) moments `M_s = ∑ |k|^{2s} |û_k|²` of the energy spectrum.
"Orthogonal moments" is not a standard name for either. Elsewhere it means moments against
orthogonal polynomials (Zernike, Legendre).

**Picture.**
- The linear part (heat/Stokes) is diagonal on `ℤ³`, with eigenvalue `−|k|²`. So it is lattice
  theory: theta series, shells, `r₃(n)`, Epstein zeta.
- The nonlinear part couples triads `k = p + q`. That is additive structure on `ℤ³`, which
  modular forms do not see.
- A modular form or `L`-series of the spectrum sees only shell totals: `E_n`, or `r₃(n)` for a
  flat spectrum. It cannot tell which modes in a shell interact with which modes in another, and
  that is where a blow-up would live.

**Library check (6 Dec 2026).**
- Octo (Mathlib), queries "sum of three squares Legendre theorem" and "number of representations
  as sum of three squares": only `Nat.sum_four_squares`, `Nat.eq_sq_add_sq_iff` and the like.
- `grep -rln "sum_three_squares\|three_squares\|threeSquare"` over `Mathlib/` and `TauCeti/`: no
  files.
- Used from Mathlib: `jacobiTheta`, `jacobiTheta_S_smul`, `isBigO_at_im_infty_jacobiTheta_sub_one`,
  `WeakFEPair`, `hasSum_mellin`, `hasSum_mellin_pi_mul₀`, `LSeries`.
- Used from TauCeti: `hurwitzClassNumber`, with first values by `decide +kernel`.
- Used from the corpus:
  - `Laplace/ThetaHeat` (heat equation for `θ₂`);
  - `Siegel/HalfIntegralLaw` (the theta monoid, `HalfIntegralLaw`);
  - `S41/EpsteinFE` (the Epstein functional equation for number-field lattices, whose pattern is
    reused);
  - `S62/LagrangianEpstein`'s `summable_norm_intVec_rpow` (sharp convergence on `ℤⁿ`);
  - F1 `ShellAbscissa`, F3 `GalerkinEnergy`, F5 `GalerkinHelicity`.
- The `Hub/` Hurwitz files were not needed: TauCeti's `H` suffices.

### 10.1 L1: the heat trace is `θ³` (`S73/LatticeHeat.lean`)

- **`hasSum_theta3`: `∑_{k∈ℤ³} e^{−πt|k|²} = θ(it)³`.** `hasSum_cube` cubes any sum over `ℤ` with
  summable norms. Also `hasSum_heatTrace`: `∑ e^{−ν|k|²τ} = θ(iντ/π)³`.
- **`theta3_inv`: `Θ(1/x) = x^{3/2} Θ(x)`.** This is Mathlib's `jacobiTheta_S_smul` cubed.
- **`tendsto_rpow_mul_theta3`: `t^{3/2}Θ(t) → 1` as `t → 0⁺`.** In the heat variables,
  `∑ e^{−ν|k|²τ} ~ (2π)³/(4πντ)^{3/2}`: Weyl's law for `T³`.
- `halfIntegralLaw_thetaCube`: `θ(z)³` has weight `3/2` on `Γ₀(4)` with trivial character, by
  `HalfIntegralLaw.mul` three times.

### 10.2 L2: shells and class numbers (`S73/LatticeShells.lean`)

- `shell n ⊂ [−⌊√n⌋, ⌊√n⌋]³` and `r3 n = #shell n`.
- **`hasSum_shells`**: a sum over `ℤ³` of `φ(|k|²)` is `∑ r₃(n) φ(n)`. The proof uses the fibres
  of `normSq` and `HasSum.sigma`. **`hasSum_r3`**: `θ(it)³ = ∑ r₃(n) e^{−πtn}`.
- **`r3_eight_mul_add_seven`: `r₃(8m + 7) = 0`**, and **`r3_four_mul`: `r₃(4n) = r₃(n)`**. Both go
  by residues mod 8 and mod 4 (`decide` over `ZMod`), then the bijection `k ↦ 2k`.
- **`r3_eq_hurwitz`: `r₃(n) = 12(H(4n) − 2H(n))` for `n < 32`.**
  - This uses TauCeti's `H`, with `H(0) = −1/12` (so `n = 0` gives `1`).
  - It is checked by `decide +kernel` in four blocks, peaking at 7.5 GB.
  - Bounding the box by `⌊√n⌋` instead of `n` cut the memory from 20.8 GB.
  - The identity is Gauss's theorem in Zagier's form `θ³ = 12(𝓗|U₄ − 2𝓗)`.

### 10.3 L3: the Epstein zeta function of `ℤ³` and the moments (`S73/LatticeEpstein.lean`)

- `cubeFEPair`: `θ(it)³` with itself as a `WeakFEPair`, of weight `3/2`, with root number `1` and
  constant terms `1`.
- **`completedZ3_sub`: `Λ(3/2 − s) = Λ(s)`.** `tendsto_completedZ3_residue`: the residue at `3/2`
  is `1 = covol(ℤ³)⁻¹`.
- `summable_normSq_rpow`: `∑_{k≠0} |k|^{−2σ}` converges for `σ > 3/2`.
- **`completedZ3_eq`: `Λ(s) = π^{−s}Γ(s) ∑ r₃(n) n^{−s}`** (Mathlib's `LSeries` of `r₃`) for
  `Re s > 3/2`.
- **`mellin_heatMoment`: `∫₀^∞ τ^{w−1} M_σ(τ) dτ = Γ(w)(2ν)^{−w} ∑ r₃(n) n^{−(w−σ)}`**, for
  `M_σ(τ) = ∑_{k≠0} |k|^{2σ} e^{−2ν|k|²τ}` (the heat flow from a flat spectrum) and
  `Re w > σ + 3/2`.
  - `summable_heatMoment` gives the Gaussian decay, via `summable_of_isBigO` along `cofinite`.
  - The Mellin transform in time of a moment of the linear flow is the Epstein zeta function
    shifted by `σ`. Its first pole, at `w = σ + 3/2`, is the short-time law `M_σ ~ τ^{−(σ+3/2)}`.
    This is F1's abscissa for the coefficients `r₃(n)`.

### 10.4 L4: Galerkin on lattice balls (`S73/LatticeGalerkin.lean`)

- `ball N = {0 < |k|² ≤ N}`, symmetric (`neg_mem_ball`), without `0`.
- **`card_ball`: `#S_N = ∑_{n≤N} r₃(n)`** (`#S_3 = 26`, the 26 modes of the §9.5 script).
- **`hasDerivAt_shellEnergy`: `E_n' = T_n − 2νn E_n`**, and **`sum_shellTransfer`:
  `∑_{n≤N} T_n = 0`**. Each shell dissipates at rate `2νn`, and the nonlinearity only moves energy
  between shells.
- The same for helicity: `hasDerivAt_shellHelicity`, `sum_shellHelTransfer`.
- `IsGalerkinField.mono`, `shellHelicity_beltrami`: the Beltrami mode on `S_1` has `H_1 = 1`.

**Script** (`scripts/numerics/s73_lattice_galerkin.py`).
- Exact and asserted:
  - Gauss–Zagier for `n ≤ 300`;
  - `r₃(8m+7) = 0` and `r₃(4n) = r₃(n)`;
  - `#S_N = ∑ r₃(n)` for `N ≤ 40`.
- Floats, printed and not asserted:
  - the inversion, and Weyl's law;
  - `Z(2) = 16.5323…`;
  - the lattice count against `(4π/3)X^{3/2}`;
  - the Mellin transform of `M_1`, which matches `Γ(3)(2ν)^{−3}Z(2)` to 12 digits (`M_1` is
    computed exactly at every `τ` from `Θ` and its inversion);
  - the shell budgets on `S_4` (32 modes), which agree to `10⁻⁷` by central differences, with
    `∑T_n = ∑T^H_n = 0` to `10⁻¹⁴`;
  - the inviscid flow moving energy between shells, `E_2: 26.9 → 50.7`;
  - **a phase rotation `û_k ↦ e^{iφ_k}û_k` that keeps every `E_n` and changes every `T_n`**. So
    the shell totals do not determine the transfer.

**Not formalised.**
- Gauss's theorem `r₃(n) = 12(H(4n) − 2H(n))` for all `n`. It needs Zagier's weight-`3/2`
  Eisenstein series, or genus theory. We have `n < 32` by computation.
- Legendre's converse: every `n ≠ 4^a(8m+7)` is a sum of three squares.
- That the abscissa of `∑ r₃(n) n^{−s}` is exactly `3/2`. We have convergence beyond `3/2` and
  the pole of `Λ`. Divergence at `3/2` would follow from Landau's theorem, which is not in Mathlib.
- The residue `2π` of `Z` itself (we have `Λ`'s residue `1`; the script shows the lattice count).
- Existence of Galerkin solutions, and the limit `N → ∞`.

**Links to classical results.** Our links reached:
- Jacobi's theta inversion (1829) and Riemann's second proof (1859), for the Epstein zeta
  function of `ℤ³` (Epstein 1903);
- Weyl's law (1911) in heat-trace form;
- Legendre (1798) and Gauss (1801, *Disquisitiones*) on three squares, in Zagier's
  form with the weight-`3/2` Eisenstein series `𝓗` (1975);
- shell-to-shell transfer in turbulence (Domaradzki and Rogallo 1990), Kraichnan's triads.

The lattice reading puts them in one place. The heat flow's moments, through the Mellin transform,
are the Epstein zeta function of `ℤ³`, whose coefficients are class numbers. The flow's
nonlinearity lives on the triads, which none of these see. STRUCTURES 1.110.

**Cross-link, not built here.** Weight `3/2` (odd rank) is S76's open item "odd `n`, `Mp₂(ℤ)`"
(main session, `TauTrack/Braiding/`).

**Next.** L5, §10.5.

### 10.5 L5, §5 (iii): log-periodic poles (`S73/LogPeriodic.lean`, `S73/LatticeDyadic.lean`)

The owner approved L5 on 6 Dec 2026 (relayed by the main session), with the main session's lattice
lead to check: the dilation `k ↦ 2k` and `r₃(4n) = r₃(n)`.

**Library check (6 Dec 2026).**
- octo (Mathlib), three queries: "Mellin transform of a function satisfying `f(x/c) = c^a f(x)` has
  poles on a vertical line", "log-periodic oscillation discrete scale invariance", "Dirichlet
  series factor `1 − p^{−s}` from `f(pn) = f(n)`". Hits: `mellin_comp_mul_left`,
  `hasMellin_cpow_Ioc`, `mellin_div_const`, Dirichlet Euler products; nothing on scale-invariant
  functions or log-periodic poles.
- `grep -rln "logPeriodic\|log_periodic\|LogPeriodic\|discreteScale\|complexDimension\|selfSimilar"`
  over TauCeti, `tau-track/TauTrack` and `docs`: no files.
- Used from Mathlib: `mellin_comp_mul_left`, `mellin_const_smul`,
  `mellin_differentiableAt_of_isBigO_rpow`, `HasDerivAt.const_cpow`, `HasDerivAt.tendsto_slope`,
  `WeakFEPair.Λ₀`, `differentiable_one_div_Gamma`, `Gamma_one_half_eq`, `LSeries_sub`,
  `LSeries_sum`. From the corpus: §10.2–§10.3 (`r3_four_mul`, `completedZ3_eq`,
  `tendsto_completedZ3_residue`), F1's pole lemma as the model.

**The shell model.** The inviscid dyadic model of §4 and §9.2,
`a_j' = λ^{j−1}a_{j−1}² − λ^j a_j a_{j+1}`, `λ = 2`, `a(0) = e₀`
(`scripts/numerics/s73_log_periodic.py`, calibration).
- The blow-up is discretely self-similar, a travelling wave in `log(T − t)`:
  `a_j(T − τ) ≈ λ^{−yj} U(ρ^j τ)`, `ρ = λ^{1−y}`. The crossing times of the shells converge
  geometrically to `T = 1.687998650864(4)` with ratio `ρ = 1.5654101`, so `y = 0.3534593`. The
  amplitudes give the same `y`, and the profiles `U_j` of shells `16` to `28` agree to `10⁻⁶`.
- `U(0) ≈ 0.8407`. At `t = T` the spectrum is the power law `a_j(T) ≈ U(0)λ^{−yj}`. Its F1
  L-series has abscissa `y` and the pole line `y + πik/log λ`. Before `T` the high shells decay
  faster than any power (`U(10) ≈ 1.4·10⁻⁷`, `U(30) ≈ 4·10⁻⁴¹`), so F1's regularity index jumps
  from `∞` to `y` at `T`, and every moment with `s > y` blows up at `T` together.
- `y > 1/3`: at `T` the profile is still steeper than Onsager's fixed point, and the flux
  `λ^j a_j² a_{j+1} ~ λ^{j(1−3y)}` tends to `0`. This is consistent with §9.2's `energy_const`
  up to `T`, with the anomalous dissipation of Cheskidov–Friedlander–Pavlović only after `T`.

**Lean** (`S73/LogPeriodic.lean`, standard axioms).
- `dssChain`, `shellMoment`, **`shellMoment_dss_div`**: for the two-sided chain
  `a_j(τ) = λ^{−yj}U(λ^{(1−y)j}τ)`, every moment obeys `M_σ(τ/ρ) = λ^{2(σ−y)}M_σ(τ)`.
  `rpow_alpha`: this is `ρ^α` with `α = 2(σ − y)/(1 − y)`. So `M_σ(τ) = τ^{−α}P(log τ)` with `P`
  of period `log ρ`.
- **`mellin_lower`**: if `f(τ/ρ) = ρ^α f(τ)` on `(0, 1]`, then
  `(1 − ρ^{α−w}) ∫₀¹ τ^{w−1}f = ∫_{1/ρ}^1 τ^{w−1}f` wherever the left side converges.
  `mellinConvergent_lower_of_le`: it converges for `Re w > a` when `‖f‖ ≤ Cτ^{−a}`.
  `differentiable_mellin_period`: the right side `Q(w)` is entire.
- **`cpow_eq_one_iff_line`**: `1 − ρ^{α−w} = 0` exactly on `w_k = α + 2πik/log ρ`.
  **`tendsto_residue`**: the residue at `w_k` is `Q(w_k)/log ρ`.
- `mellin_lower_dss`: the two combined for the moments of a self-similar chain. The pole line is
  `α + 2πik/((1 − y)log λ)` (`log_rho`).
- Witness `dsiWitness = τ^{−α}cos(2π log τ/log ρ)` meets every hypothesis
  (`mellin_lower_witness`).

**Matched** (script (3)). Write `τ^α M_σ(T − τ) = P(log τ)` and measure the Fourier coefficients
`c_m` of `P` over sixteen periods. By `tendsto_residue`, `c_m = Q(w_{−m})/log ρ`. By Poisson
summation over the shells, `Q(w) = ∫₀^∞ x^{w−1}U(x)²dx` at the line points; `U` is computed from
the history of one shell (`j = 24`).

| `σ` | `α` | `c₀` (moments) | `c₀` (profile) | `c₁` (moments) | `c₁` (profile) |
|---|---|---|---|---|---|
| 1 | 2 | 2.748926 | 2.748924 | `9.7786·10⁻⁵ − 8.9133·10⁻⁵ i` | `9.7792·10⁻⁵ − 8.9013·10⁻⁵ i` |
| 1.5 | 3.5467 | 5.684059 | 5.684038 | `−6.7180·10⁻⁴ − 1.18740·10⁻³ i` | `−6.7178·10⁻⁴ − 1.18696·10⁻³ i` |
| 2 | 5.0934 | 17.97911 | 17.97898 | `−1.33275·10⁻² + 2.5541·10⁻³ i` | `−1.33279·10⁻² + 2.5563·10⁻³ i` |

The pole line has spacing `2π/log ρ = 14.0203`. The oscillation is small, `|c₁/c₀| = 5·10⁻⁵` at
`σ = 1`, because `U` is smooth: the Mellin transform of a smooth profile decays fast along
vertical lines. At `σ = 0.75` the agreement in `c₁` drops to `3·10⁻²`, and at smaller `σ` the
non-self-similar low shells, which add a term of relative size `τ^α`, dominate.

**The lattice lead, checked** (`S73/LatticeDyadic.lean`, standard axioms).
- **`LSeries_r3_dyadic`**: `(1 − 4^{−s}) ∑ r₃(n)n^{−s} = ∑_{4∤m} r₃(m)m^{−s}` for `Re s > 3/2`.
  The lead is right here.
- `Z3`: the Epstein zeta function of `ℤ³` written with `1/Γ` and Mathlib's entire `Λ₀`.
  - `differentiableAt_Z3`: it is differentiable at every `s ≠ 3/2`.
  - `Z3_eq_LSeries`: it is the series for `Re s > 3/2`.
  - **`Z3_zero : Z(0) = −1`**.
  - **`tendsto_Z3_residue`**: the residue at `3/2` is `2π`, which closes an item left open in
    §10.4.
- **`primZ_line`**: the continuation `(1 − 4^{−s})Z(s)` of the primitive series vanishes on the
  whole line `s ∈ (πi/log 2)ℤ`, `s = 0` included. The lead is right here too: the lattice's own
  dyadic self-similarity puts no poles on that line. Script (6): `Z(πi/log 2) = 2.4761 − 4.6929 i`,
  finite.
- **The correction.** Take a dyadic self-similar spectrum on the full lattice, energy per mode
  `n^{−α}p(log₄ n)` with `p = ∑ c_j e^{2πijx}`, so `E(4n) = 4^{−α}E(n)` (`dssShell_four_mul`). Its
  poles are not on the dyadic factor's line `s = −α + iθ_k`, `θ_k = πk/log 2`:
  - **`LSeries_dssShell`**: `∑ E(n)n^{−s} = ∑_j c_j Z(s + α − iθ_j)`.
  - **`differentiableAt_dssCont_dyadic`**: the continuation is regular on the dyadic line.
  - **`tendsto_dssCont_residue`**: the poles are on the Weyl-shifted line `s = 3/2 − α + iθ_k`,
    with residues `2πc_k`.
  The reason: `n^{iθ_j}` is a complex power, so each Fourier mode of `p` only shifts `Z`, and `Z`
  has one pole. The dyadic factor's own line survives only for spectra on finitely many dyadic
  rays `{4^a m}`, a shell model inside `ℤ³`: F1's `LSeries_fixedPoint` is the single ray
  `m = 1`.
- Script (7): the heat flow from `E(n) = r₃(n)n^{−1}(1 + ½cos(θ₁ log n))`, moment `σ = 2`.
  - `M(τ)` minus the three Weyl-line terms (`2πΓ(5/2)τ^{−5/2}` and the conjugate pair
    `2π·½·Re[Γ(5/2 + iθ₁)τ^{−iθ₁}]τ^{−5/2}`), minus `D(−2)`, leaves `−24.9617τ` at `τ = 10⁻³`.
  - That is the next `Γ`-pole term, `−D(−3)τ = −24.9655τ`, and no `τ^{−1}` term from the dyadic
    line.

**§5 verdict.** Item (iii) holds as a computation. The dyadic model's blow-up is discretely
self-similar, and every moment's Mellin transform in `T − t` continues past its abscissa with a
vertical line of poles. Their positions and residues are proved in general and match the
numerics to three or four digits. But each datum of the continuation is a datum of the profile in
physical space:
- the real part `α_σ = 2(σ − y)/(1 − y)` is the blow-up rate of `M_σ`, and `y` is F1's abscissa
  at `T`;
- the spacing `2π/log ρ` is the scale ratio of the travelling wave;
- the residues are the Mellin transform of the profile `U` at the line points, that is, the
  Fourier coefficients of the log-periodic modulation (Poisson summation).

The continuation therefore re-encodes the profile without loss; it does not add information
about it. Measured against §5's criterion, the Dirichlet language renames sums for the flow.

What it does decide is a lattice question. Whether a dilation symmetry produces poles is fixed by
`Z`'s global analytic structure (one pole, from the theta inversion of §10.1). The exact symmetry
`r₃(4n) = r₃(n)` produces none, and a self-similar spectrum has its line pinned to the
Weyl-shifted abscissa. That is a statement about `ℤ³` (modularity and Weyl's law), not about
the nonlinearity.

Recommendation: keep the Dirichlet and Mellin dictionary (abscissa = regularity index, pole
line = self-similar profile, residues = Mellin transform of the profile). Stop it as a route to
new information on blow-up, as §5 itself prescribes. The decision is the owner's.

**Decision (owner, 8 Dec 2026, relayed by the main session).** The owner accepted the
recommendation: the Mellin continuation is kept as a dictionary, and the route is stopped. His
words are recorded in `docs/private/OWNER-WORDS.md`. The §5 (iii) question is closed.

**Not formalised.**
- The existence of the travelling wave for the dyadic model: the functional ODE
  `U'(x) = λ^{−y}U(x)U(ρx) − λ^{2y−1}U(x/ρ)²` with its eigenvalue `y`, and convergence of the
  one-sided chain to it. Both are numerical.
- Poisson summation `Q(w_k) = ∫₀^∞ x^{w_k−1}U(x)²dx`. It needs a `zpow` partition of `(0, ∞)`
  and a sum–integral interchange; the script checks it.
- Convergence of the Mellin integral of `M_σ` from the scale law alone (we assume a bound
  `‖f‖ ≤ Cτ^{−a}`).

**Links to classical results.**
- Discrete scale invariance and log-periodic corrections (Sornette, 1998).
- The poles of a self-similar fractal string as its complex dimensions (Lapidus–van Frankenhuijsen).
- Travelling-wave blow-up in renormalised shell-model variables (Mailybaev, 2012, arXiv
  1201.1631), whose renormalisation picture is the `U` above.
- The fixed point `1/3` and anomalous dissipation (Katz–Pavlović; Cheskidov–Friedlander–Pavlović).
- On the lattice: `r₃(4n) = r₃(n)` (Legendre, Gauss), Epstein's functional equation, the residue
  `2π` as the volume `4π/3` of the unit ball times `3/2`, Weyl's law.

Our links reached these classical results. The residues of a self-similar blow-up are Mellin
transforms of its profile, which is Poisson summation over shells. And the poles of a dyadic
self-similar spectrum on `ℤ³` lie on the Weyl-shifted abscissa because `Z` has one pole.
STRUCTURES 1.112.

**Cross-link, not built here.** S76's metaplectic work (STRUCTURES 1.111, main session) treats odd
rank and `θ(τ)³` under `Mp₂(ℤ)`. That is the modular side of the single pole used above.

**Next.** The owner asked (7 Dec 2026) to try the Dirichlet `L`-functions and the newform's
eigenvalues before stopping: round 7, §11.

## 11. Round 7: Hecke rays, the newform's eigenvalues, quaternion neighbours (7 Dec 2026)

The owner (7 Dec 2026, relayed by the main session) asked not to stop at §10.5's verdict. He
asked us to use the Dirichlet `L`-functions and their derivatives, and the eigenvalues of our
Hecke newform. On the terms: Hecke eigenvalues belong to newforms. Here the newform is the
weight-10 form of level 2, reached from `θ³` and its cubic harmonic through Shimura's
correspondence. The Dirichlet `L`-functions `L(s, χ_{−n₀})` enter twice: as the per-ray factors
of `r₃`, and as the twists `f ⊗ χ_{−n₀}`.

**Picture.**
- §10 saw only shell totals, and found one pole. A shell `n` is not one object, though. It sits on
  a ray `n₀m²` (`n₀` with no odd square factor), and along a ray `r₃` is multiplicative, with Euler
  factor `ζ(s)ζ(s − 1)/L(s, χ_{−n₀})`. So the zeros of the Dirichlet `L`-function are poles of the
  ray. H1.
- The degree-four anisotropy of a shell, `B(n) = ∑_{|k|²=n} P₄(k)`, is a Hecke eigenform of weight
  `11/2`, and its eigenvalues are the `a_p` of the newform `f`. H2.
- The Hecke operators are geometric. The `p + 1` quaternions of norm `p` (up to units) act on
  `ℤ³` by rotation-dilations `x ↦ γxγ̄`. These are symmetries of Navier–Stokes on `T³`, and summing
  over them is `T(p²)`. H3.
- Averaging over them shrinks the anisotropy by the exact factor `λ_p/(p⁴(p + 1))`, which Deligne
  bounds by `2√p/(p + 1)`. Over `j` steps of the `(p + 1)`-regular tree the factor is of order
  `p^{−j/2}`. H4, with the gap stated there.

**Library check (7 Dec 2026).**
- Used from Mathlib:
  - `DirichletCharacter.LFunction`, `differentiable_LFunction`, `LFunction_eq_LSeries`,
    `LSeries_ne_zero_of_one_lt_re`, `LSeries_changeLevel`;
  - `ZMod.χ₄`, `jacobiSym.at_neg_one`, `riemannZeta`, `differentiableAt_riemannZeta`;
  - the identity theorem (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`,
    `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`);
  - `LSeries_convolution`, `ArithmeticFunction.IsMultiplicative`, `ℍ[ℤ]`.
- Used from the corpus:
  - `CauchyDirichlet/Bell` (`heckePoly`), with the Witt picture of `Hub/LocalFactors` and
    `Hub/ArithmeticZeta`, read-only;
  - S73's `LatticeShells` (`r3`, `shell`) and `LatticeGalerkin` / F3 `GalerkinEnergy` (the Galerkin
    system).
- S76 §1j (STRUCTURES 1.113, main session) proves that the `P₄` theta vector is modular of weight
  `11/2`. Round 7 does not repeat that: it proves the Hecke relation from the quaternion
  neighbours.

### 11.1 H1: rays and their Euler factors (`S73/RayEuler.lean`)

- **Named input.** `HurwitzRec r p`, Hurwitz's recursion
  `r(p²n) = (p + 1 − (−n/p))r(n) − p r(n/p²)` at an odd prime `p`. For `r₃` this is Hurwitz's
  theorem (1907). Witnesses:
  - `hurwitzRecAt_r3_small` (`decide +kernel` on `r₃`) for `p = 3`, `n ≤ 3` and `p = 5`, `n ≤ 2`;
  - the script (1), for `p ≤ 13` and `p²n ≤ 120000`;
  - §11.2 derives it from Pall's neighbour count (`hurwitzRecAt_of_neighbourCount`).
- **One prime.**
  - `ray_pow`: `r(Np^{2j}) = r(N)·(σ(pʲ) − χσ(pʲ⁻¹))` if `p² ∤ N`.
  - `bell_ray`: as power series,
    `(∑ r(Np^{2j})Xʲ)·(1 − (p + 1)X + pX²) = r(N)(1 − χ(p)X)`. This is the local factor
    `(1 − χ(p)X)/((1 − X)(1 − pX))`: in the Witt language of `Hub/LocalFactors`, the virtual
    vector `[1] + [p] − [χ(p)]`.
- **All primes.** `ray_eq`: **`r(n₀m²) = r(n₀)·((σ₁·1_odd) ⋆ (μ·χ))(m)` for every odd `m`.** The
  proof is strong induction on `m` through `minFac`, using that `rayFactor` is multiplicative.
- **The `L`-series.** `LSeries_ray`: for `Re s > 2`,
  **`∑_{m odd} r(n₀m²)m^{−s} = r(n₀)(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ)`**, with
  `χ = (−n₀/·)` on odd `m` (`LSeries_rayChar_mul_mu`: `L(s, χ)L(s, μχ) = 1`).
- **Zeros become poles (`n₀ = 1`).**
  - `rayChar_one_eq`, `LSeries_rayChar_one`: the ray character is `χ₄`, and Mathlib's entire
    `L(s, χ₄)` continues the denominator.
  - `LSeries_ray_one`: `rayOne c s = c(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ₄)` is the
    continuation.
  - **`tendsto_norm_rayOne`**: at a zero `ρ ≠ 1, 2` of `L(s, χ₄)` where the numerator does not
    vanish, `‖rayOne c s‖ → ∞` as `s → ρ`. The zeros of `L(s, χ₄)` near `ρ` are isolated by the
    identity theorem, since `L(2, χ₄) ≠ 0`. Whether the numerator vanishes at `ρ` (a common zero
    of `ζ` and `L(s, χ₄)`) is a hypothesis, `hN`, with no witness.
    - At the trivial zeros `ρ = −1, −3, …` of `L(s, χ₄)` (`χ₄` is odd), `ζ(ρ − 1)` vanishes too,
      so `hN` fails and the ray is finite there: `0.013054` at `−1` and `−0.004563` at `−3`
      (script (8)).
    - So only nontrivial zeros of `L(s, χ₄)` can be poles, and Mathlib names none. (Main session,
      7 Dec 2026.)
  - **The factor 2.** `ray_one_shell_series`: in the shell variable `n = m²` the series is `rayOne`
    at `2s`. `tendsto_norm_rayOne_half`: the poles sit at `ρ/2`. With a self-similar profile
    `n^{−α}p(log₄ n)` along the ray they move to `ρ/2 − α + iθ_j`, as in §10.5.
- **Derivatives.** `D_log = −d/ds` (DICTIONARY §14) turns the ray into its ghost components.
  - With `a(pᵏ) = r₃(n₀p^{2k})/r₃(n₀)`, Newton's identity `k a(pᵏ) = ∑_{i≤k} g_i a(p^{k−i})` holds
    with `g_i = 1 + pⁱ − χ(p)ⁱ`, the ghost components of `[1] + [p] − [χ(p)]` (script (2′), exact,
    133 cases).
  - So `D_log` of the ray has Dirichlet coefficients `Λ(pⁱ)g_i`. A zero of `L(s, χ)` of order `m`
    is a simple pole of `D_log` of the ray with residue `m`.
- **The dyadic factor, again.** For `n₀ ≡ 3 mod 8` the ray character is `χ_{−n₀}` with its value
  `χ_{−n₀}(2) = −1` removed, so `L(s, χ) = (1 + 2^{−s})L(s, χ_{−n₀})`.
  - The ray then has poles on `Re s = 0` at `s = πi(2k + 1)/log 2`, where the numerator is
    nonzero.
  - In the shell variable these are `πi(k + ½)/log 2`, half-way between the points of §10.5's
    dyadic line `(πi/log 2)ℤ`.
  - Script (8), `n₀ = 3`: `|1 + 2^{−s}| < 10⁻³⁰` there, and `ε|F(s_k + ε)|` settles at `9.33108`
    (`k = 0`) and `19.5079` (`k = 1`), which is `|N(s_k)|/(log 2·|L(s_k, χ_{−3})|)`.
  - For `n₀ ≡ 1, 2 mod 4` the character already vanishes at `2`. For `n₀ ≡ 7 mod 8` the ray is
    empty (Legendre).
  - On the full ray (`m` even allowed) `r₃(4n) = r₃(n)` gives the factor `(1 − 2^{−s})^{−1}`, which
    cancels the numerator's `1 − 2^{−s}`. This is not in Lean.
- Script (2): the ray law holds on 326 rays `n₀ < 400` up to `n₀m² ≤ 120000`. Script (7): at
  `s = 5` the partial sums match the formula to 7–8 digits.

### 11.2 H2: the anisotropy is the newform (`S73/QuaternionNeighbours.lean`)

- `qact γ x = γxγ̄` (`qact_eq_conj` in `ℍ[ℤ]`), with the integer matrix `g(γ)`:
  - `dot_qact`: `gx · gy = N(γ)² x · y`;
  - `hurwitz_qx_dvd` (and `qy`, `qz`): for a Hurwitz quaternion `γ = (A + Bi + Cj + Dk)/2`,
    `A, B, C, D` odd, the matrix `g(A, B, C, D)` is divisible by 4, so `γxγ̄ = g(A, B, C, D)x/4` is
    still integral.
- `lipschitz p`, `card_lipschitz`: `8(p + 1)` quaternions of norm `p = 3, 5, 7, 11, 13`.
- **The rotation averages.** `sum_P4_qact_three` … `sum_P4_qact_thirteen`:
  **`∑_{N(γ)=p} P₄(γxγ̄) = 8λ_p P₄(x)`**, with `λ_p = −156, 870, −952, −56148, 178094`. The proofs
  are ring identities over the explicit lists. `ramanujan_small`: `λ_p² < 4p⁹` for these `p`.
- **Pall's count (named input).** `NeighbourCount p n χ`: a point `y` of the shell `p²n` equals
  `γxγ̄` for exactly `8(1 + χ[p ∣ y] + p[p² ∣ y])` pairs. `decide +kernel` witnesses cover
  `(p, n) = (3, 1), (3, 2), (3, 3), (5, 1), (5, 2)`; script (3) covers `p = 3, 5, 7` and
  `n < 40`.
- **From neighbours to Hecke.**
  - `sum_neighbours`: `∑_{|x|²=n} ∑_γ F(γxγ̄) = 8(S_F(p²n) + χ·[p-part] + p·[p²-part])`.
  - `sum_shell_dvdAll`: the `p`- and `p²`-divisible parts are lower shells, by `y = c·y′`.
  - `hecke_of_neighbourCount`: for `F` homogeneous of degree `d`, the sum is
    `8(S_F(p²n) + χp^d S_F(n) + p^{1+2d}S_F(n/p²))`.
  - With `F = 1`: `hurwitzRecAt_of_neighbourCount`, Hurwitz's recursion, which feeds H1.
  - With `F = P₄` (`d = 4`): **`heckeB_of_neighbourCount`**,
    `B(p²n) + (−n/p)p⁴B(n) + p⁹B(n/p²) = λ_p B(n)`. `hecke_three_one` is the instance at `(3, 1)`.
- **The newform.** Script (5): the relation holds for the 67 odd primes `p ≤ 337`, and
  `λ_p = a_p` of `f = η(z)⁸η(2z)⁸(2E₂(2z) − E₂(z)) = q + 16q² − 156q³ + …`, the newform spanning
  `S₁₀(Γ₀(2))`. `λ_p² < 4p⁹` throughout (Deligne).
- **Two steps.** `sum_P4_qact_nine`: the 104 quaternions of norm 9 average `P₄` by `λ₃² − 3⁹`,
  the Hecke relation `a(p²) = a(p)² − p⁹`. `sum_P4_two_steps`: pairs of norm-3 steps give
  `(8λ₃)²`.
- Waldspurger's formula (`b(D)² ∝ L(f ⊗ χ_{−D}, 5)·D^{9/2}` up to local factors `[memory]`) was not
  computed. The local factor at 2 for this level-2 form is not settled here.

### 11.3 H3: rotation-dilations are symmetries of Navier–Stokes (`S73/LatticeSimilitude.lean`)

- `IsSimilitude M c` (`MᵀM = c·1`); `isSimilitude_qmat`: the quaternion matrices, `c = N(γ)²`.
- `dot_gV`, `ksq_gW` (`|gk|² = c|k|²`), `leray_gW` (`P_{gk}(gw) = gP_k w`), `nonlin_push`
  (**`B_{gk}(v) = c·gB_k(u)`**), `galerkinField_push`.
- **`galerkinSolution_push`**: if `U` solves the Galerkin system on `S` with viscosity `ν`, then
  `V(t) = push g (U(ct))` solves it on `gS` with the same `ν`. In physical space this is
  `v(x, t) = g u(gᵀx, ct)`: the scaling `λu(λx, λ²t)`, a rotation, and the isogeny `gᵀ` of `T³`.
- `norm_push_sq`: `|gv|² = c|v|²`.
- **The tree.** Primitive Lipschitz quaternions of norm `pʲ` number `8(p + 1)p^{j−1}` (script (6)),
  the non-backtracking walks of length `j` on the `(p + 1)`-regular tree. Summing over a vertex's
  neighbours is `T(p²)` on `θ³` (§11.2). This is the Eichler–Pizer picture of Brandt matrices as
  Hecke operators, for the Hurwitz order, whose class number is one `[memory]`.

### 11.4 H4: the toy conjecture, made precise

**What is exact.**
- `ensemble_energy`, `ensemble_P4_moment` (`p = 3`): the `8(p + 1)` images of one Galerkin field
  under the norm-`p` quaternions have total energy `8(p + 1)p²E` and total cubic moment
  `8λ_p p²A₄`, where `A₄ = ∑_k |û_k|²P₄(k)`.
- So the normalised anisotropy `A₄/(|k|⁴E)` of the ensemble is the original one times
  **`λ_p/(p⁴(p + 1)) = 2√p cos θ_p/(p + 1)`**, with `a_p = 2p^{9/2}cos θ_p`. Values, script (9):
  - `−13/27 ≈ −0.4815` at `p = 3` (bound `0.8660`);
  - `0.2320` at `p = 5`, `−0.0496` at `p = 7`, `−0.3196` at `p = 11`, `0.4454` at `p = 13`.
  Deligne's bound gives `|factor| ≤ 2√p/(p + 1) < 1` for every `p`.
- **Per-step leakage along the tree.** Over `j` non-backtracking steps the factor is
  **`c_j = p^{−j/2}·(p/(p + 1))·(U_j − U_{j−2}/p)(cos θ_p)`**, with `U_j` the Chebyshev polynomials
  of the second kind.
  - Exact by sympy for `p = 3`, `j ≤ 3` and `p = 5`, `j ≤ 2`, and in Lean at `p = 3`, `j = 2`.
  - It follows from the Hecke recursion `L(p^{j+1}) = λ_p L(pʲ) − p⁹L(p^{j−1})` and the removal of
    backtracking, `L_prim(pʲ) = L(pʲ) − p⁸L(p^{j−2})`.
  - So `|c_j| ≤ (j + 1)p^{−j/2}`. The anisotropy of the ensemble leaks at the rate `p^{−1/2}` per
    step: the Ramanujan rate of the tree. The first step alone gives at most `2√p/(p + 1)`.

**Toy conjecture.** For an ensemble of Galerkin flows closed under the neighbour maps (a
Hecke-invariant ensemble), the cubic anisotropy at scale `pʲ` decays like `p^{−j/2}`, with the
phases `jθ_p` of the newform.

**The gap, stated.**
- A single solution is not an ensemble. The images `push g U` are different solutions on
  different lattice sets, not parts of one flow, and the dynamics choose one branch at each step.
- A flow's cascade is not shown to be a walk on the tree. A blow-up would need exactly the
  coherence between branches that averaging removes.
- So the conjecture is about Hecke-equivariant ensembles, and what it says about a single flow is
  open.

### 11.5 Not formalised; links

**Not formalised.**
- Pall's count for all `n`. It needs the arithmetic of the Hurwitz order: factorisation up to
  units, and the count of lifts.
- Hurwitz's recursion for `r₃` at every prime: a named input, with witnesses.
- The identification of `λ_p` with the newform's `a_p` (script) and Deligne's bound beyond
  `p ≤ 13`.
- Waldspurger's formula, and the twisted central values `L(f ⊗ χ_{−n₀}, 5)`.
- The full-ray cancellation of `1 − 2^{−s}`. The pole theorem for rays other than `n₀ = 1`. The
  ghost-component identity of `D_log` (script only).
- A witness for `tendsto_norm_rayOne`'s hypothesis `hN`. It needs a named nontrivial zero of
  `L(s, χ₄)` at which the numerator is nonzero; at the trivial zeros it vanishes too.
- The toy conjecture.

**Links to classical results.**
- Hurwitz (1907) for `r₃(p²n)`; Venkov (1929) and Pall (1940) for the quaternion proof and the
  neighbour counts; Hurwitz (1896, 1919) for the order.
- Eichler (1955) and Pizer (1980) for Brandt matrices as Hecke operators; Shimura (1973) and Cohen
  (1975) for `θ³` and its harmonic twist in half-integral weight.
- Kohnen–Zagier (1981) and Waldspurger (1981) for the central values `[memory]`; Deligne (1974) for
  `|a_p| ≤ 2p^{9/2}`; Lubotzky–Phillips–Sarnak (1986–88) for the Hecke operators on `S²` and the
  rate `√p` on the tree; Ihara for the non-backtracking count.

Our links reached these. The anisotropy factor of an ensemble under the Navier–Stokes
symmetries `x ↦ γxγ̄` is the eigenvalue of the weight-10 newform divided by `p⁴(p + 1)`. The ray
of a lattice shell has the Dirichlet `L`-function as its denominator, so its zeros are poles in
the shell variable at `ρ/2`. For `n₀ ≡ 3 mod 8` the removed Euler factor at 2 puts poles half-way
along §10.5's dyadic line. STRUCTURES 1.114.

**Next (proposals, not agreed).**
- (a) Pall's count in Lean from the Hurwitz order, which turns the named input into a theorem.
- (b) Waldspurger at odd `D`, with the local factor at 2 settled numerically first.
- (c) A Galerkin experiment: follow one flow's cubic moment across shells `pʲn₀`, and compare it
  with the ensemble rate `c_j`. This tests how far a single branch departs from the average.

## 12. Round 8: Pall's count, rotation averages at every prime, the joint statement (7 Dec 2026)

The owner (7 Dec 2026, relayed by the main session) asked for the Shimura lift and Pall's count,
with the joint statement. The main session builds the Hurwitz side (S76 §1k: `HopfCount`,
`ShimuraLift`, `HurwitzTheta`). Round 8 proves §11.5's proposal (a) and the rotation average at
every odd prime, and joins the two sides. Commits `1e3c300`, `70589bc`, `7ac44b5`.

**Picture.**
- Round 7 proved the Hecke relation of `B(n) = ∑_{|k|²=n} P₄(k)` from two named inputs, with
  witnesses for `p ≤ 13`: Pall's neighbour count and the rotation average. Round 8 proves both
  for every odd prime, so the relation holds for every odd `p` and every `n`.
- **Pall's count is the geometry of the conic `x² + y² + z² = 0` over `𝔽_p`.**
  - A quaternion of norm `p` maps `ℤ³` onto an isotropic line mod `p`.
  - Each isotropic line comes from exactly eight such quaternions: the units on the right.
  - Counting the neighbours of `y` is counting isotropic lines in the plane `y^⊥`, a point count
    on a conic.
- **The rotation average is invariant theory.**
  - `∑_{N(γ)=p} P₄(γxγ̄)` is invariant under the tetrahedral group `T`, generated by the units
    `i, j, k` on the right and by a permutation of the coordinates of `ℤ⁴` that realises the
    3-cycle.
  - The harmonic quartics invariant under `T` are the multiples of `P₄`.
- **The join.** The eigenvalues `λ_p` are exactly the input that the Euler product of the
  weight-10 Hurwitz theta series needs, so the hypothesis of S76's `hasSum_eulerProduct` is now
  a theorem.

### 12.1 Pall's count (`S73/PallCount.lean`, `1e3c300`)

- **Arithmetic of `ℤ⁴`.** Hamilton product, conjugate, multiplicativity of the norm,
  associativity, cancellation (`qmul`, `qnorm_qmul`, `qmul_left_cancel`). The action is
  multiplicative, `qact (αβ) = qact α ∘ qact β`, and it scales the dot product by `N(γ)²`
  (`qact_qmul`, `dot3_qact`). Its transpose is the action of `γ̄` (`qact_qconj_apply`). On cross
  products, `γxγ̄ × γzγ̄ = N(γ) γ(x × z)γ̄` (`cross_qact`).
- **Lines.** For `N(γ) = p` the image of `qact γ` mod `p` is a line, spanned by the first column
  whose diagonal entry is nonzero mod `p` (`par_qact`, `wv`, `wv_spec`). The line is isotropic.
- **Uniqueness** (`exists_unit_of_par`). If two quaternions of norm `p` have the same line, the
  diagonal of `γ̄δ` vanishes mod `p`, so `p ∣ γ̄δ` and `δ = γu` with `u` one of the eight units.
- **Existence** (`exists_of_isotropic`, `descent`). Start at the pure quaternion `v` of the
  balanced residues, `N(v) = mp` with `m < p`. Its action `x ↦ 2(v·x)v − |v|²x` has the given
  line as image. Then run Euler and Lagrange's descent: `α ↦ αβ̄/m` for `m` odd, `α ↦ α(1 + u)/2`
  for `m` even. Right multiplication keeps the line.
- **Counts.**
  - Eight quaternions per line (`card_filter_par`).
  - The double count `#{γ : P(line)}·(p − 1) = 8·#{w ≠ 0 isotropic : P(w)}` (`card_filter_mul`).
  - Tau Ceti's point counts on quadrics give `p²` isotropic vectors in `𝔽_p³`, so
    `r₄(p) = 8(p + 1)` (`card_lipschitz_prime`).
  - In a nondegenerate plane `y^⊥` there are `p + (−|y|²/p)(p − 1)` isotropic vectors
    (`card_isotropic_perp`), and a tangent plane holds one line (`par_of_isotropic`).
- **The three cases** (`card_fibre_eq`). `y ∈ γℤ³γ̄` iff `p² ∣ γ̄yγ`, which gives:
  - `p ∤ y`: 8 pairs (lifting from `p` to `p²` with `|y|² ≡ 0 mod p²`);
  - `y = py′`, `p ∤ y′`: `8(1 + (−n/p))` pairs;
  - `p² ∣ y`: `8(p + 1)` pairs.
- **`neighbourCount_pall`**: `NeighbourCount p n (−n/p)` for every odd prime `p` and every `n`.
- **`hurwitzRecAt_prime`**: Hurwitz's recursion for `r₃` at every odd prime and every `n`. The
  named input `HurwitzRec` of §11.1 is now a theorem at odd primes.

### 12.2 The rotation average (`S73/RotationAverage.lean`, `70589bc`)

- **Invariance.**
  - `γ ↦ γu` permutes the quaternions of norm `p`, and `qact (γu) = qact γ ∘ qact u`, so the sum
    is invariant under the half-turns `qact i`, `qact j`, `qact k` (`sum_qact_unit`).
  - For the cyclic shift `C(x₀, x₁, x₂) = (x₁, x₂, x₀)`, `γ(Cx)γ̄ = C(σ(γ)xσ(γ)‾)` with
    `σ(a, b, c, d) = (a, d, b, c)` (`qact_cyc`, found by script), and `P₄ ∘ C = P₄`, so the sum
    is invariant under `C` (`sum_cyc`).
- **The `T`-average** (`tavg`). For each `γ`,
  `∑_{t ∈ T} P₄(γ(tx)γ̄) = 2(∑ᵢ P₄(γeᵢγ̄))P₄(x)`. This is one polynomial identity in seven
  variables, checked by `ring` in about 45 s. It is the statement that the `T`-invariant harmonic
  quartics are `ℚ·P₄`, applied to the harmonic `x ↦ P₄(γxγ̄)`.
- **`two_mul_sum_P4_qact`** (every `p`): `2∑_{N(γ)=p} P₄(γxγ̄) = (∑_{N(γ)=p} P₄(γe₀γ̄))P₄(x)`.
- **Integrality** (`sixteen_dvd_sum`).
  - For odd `N(γ)`, `γe₀γ̄ = (u, 2v, 2w)` with `u` odd and `u² + 4v² + 4w² = N(γ)²`.
  - So `P₄(γe₀γ̄) = 5(u⁴ + 16v⁴ + 16w⁴) − 3N(γ)⁴ ≡ 2 mod 16`, checked in `ZMod 16`.
  - With `r₄(p) = 8(p + 1)`, the sum is `≡ 16(p + 1) ≡ 0 mod 16`.
- **`lam p = (1/16)∑_{N(γ)=p} P₄(γiγ̄)`**, and `sum_P4_qact_prime`:
  `∑_{N(γ)=p} P₄(γxγ̄) = 8λ_p P₄(x)`. `lam_three` … `lam_thirteen` recover round 7's values
  `−156, 870, −952, −56148, 178094`.
- **`heckeB_all`**: for every odd prime `p` and every `n`,
  `B(p²n) + (−n/p)p⁴B(n) + [p² ∣ n]p⁹B(n/p²) = λ_p B(n)`. This is the `∀ p n` statement in the
  shape the main session asked for.

### 12.3 The joint statement (`S73/JointHecke.lean`, `7ac44b5`)

- `hasSum_cube`: `Θ_{P₄}(τ)(0) = (4/5)∑_n B(n)qⁿ`. It regroups S76's `cubeThetaVecP4_zero_int` by
  shells, with summability from the lattice sum of `√2ℤ³` (`summable_thetaCosetH_term`).
- **`joint_weight_eleven_halves`** combines three statements:
  - the `P₄` theta vector of `√2ℤ³` is modular of weight `11/2` for `Mp₂(ℤ)` (S76's
    `cubeThetaVecP4_mslash`);
  - its `0`-component is `(4/5)∑ B(n)qⁿ`;
  - `B` satisfies `T(p²)` with eigenvalue `λ_p` at every odd prime.
- `heckeRel_P4Z`: the same relations as `ShimuraLift.HeckeRel` (`cubeSum_P4Z_eq_B`).
- **`joint_weight_ten`.** The `P₄ ∘ Hopf` theta vector of `√2ℤ⁴` is modular of weight `10`. Its
  components `0 + h` are `768∑a(n)qⁿ` with
  `∑a(n)n^{−s} = (1 − 2^{4−s})⁻¹∏_{p odd}(1 − λ_p p^{−s} + p^{9−2s})⁻¹`.
  - This holds unconditionally: `heckeRel_P4Z` discharges the hypothesis of S76's
    `hasSum_eulerProduct`.
- **At a prime.**
  - `lift_prime`: the lift coefficient is `A(p) = 12λ_p`.
  - `sum_hur_prime`: the Hurwitz sum `∑_{N(γ)=p} P₄(γiγ̄)` is three times the Lipschitz sum
    `16λ_p`.

### 12.4 Not formalised; links

**Not formalised.**
- `λ_p = a_p` for the level-2 weight-10 newform. This needs the scalar `Γ₀(2)` form behind
  `Θ(0) + Θ(h)` (S76 §1k) and the one-dimensional new space. Evidence so far: numerically
  `A = 12a_f` for `n ≤ 400` (S76), `λ_p = a_p` for 67 primes (round 7 script), and `p ≤ 13` in
  Lean.
- Deligne's bound for all `p`; Waldspurger (§11.5 (b)); the one-flow experiment (§11.5 (c)).
- `r₄(n) = 8σ(n)` for odd composite `n`. Only the prime case is in Lean.

**Links to classical results.**
- Pall (1940) and Venkov (1929) for the neighbour counts, here from the conic over `𝔽_p`.
- Jacobi (1829) for `r₄(p) = 8(p + 1)`, here from Tau Ceti's quadric point counts.
- Hurwitz (1907) for the recursion of `r₃` at every odd prime; Hurwitz (1896, 1919) for the
  order.
- Euler and Lagrange (1770) for the descent.
- Eichler (1955) and Brandt for Hecke operators as rotation averages on a definite quaternion
  algebra; Klein for the invariants of the tetrahedral group.
- Shimura (1973), Niwa and Shintani (1975), and Ponomarev for the correspondence from weight
  `11/2` to weight `10` through theta series of quaternion orders.
- Each Hurwitz quaternion of odd norm has 8 Lipschitz associates among its 24 `[memory]`, which
  fits the factor 3 of `sum_hur_prime`. Our route to that factor goes through the Hecke relation
  and S76's lift.

Our links reached these. Pall's count is a point count on the conic of `ℤ³` mod `p`. The rotation
average at `p` is Klein's invariant `P₄` of `T`, scaled by `8λ_p`. The `λ_p` from Navier–Stokes
similitudes on `T³` are the Euler factors of the weight-10 lift. STRUCTURES 1.116.

**Next (proposals, not agreed).**
- (a) The scalar `Γ₀(2)` form and `λ_p = a_p(f)` (joint with S76).
- (b) `r₄(n) = 8σ(n)` and Pall's count at composite `n`, by the same conic over `ℤ/n`.
- (c) §11.5 (b) and (c) as before.

## 13. Round 9: the level-2 newform, its Fricke sign, and `λ_p = a_p(f₂)` (7 Dec 2026)

The owner approved §12.4 proposal (a) on 7 Dec 2026 (relayed by the main session), jointly with
S76. The main session builds the scalar `Γ₀(2)` form `thetaQ = Θ(0) + Θ(h)` in
`Braiding/HurwitzGammaZero.lean`; its Waldspurger stage came first (`9520836`). S73 builds the
newform, its Fricke sign and the Sturm comparison. Commit `0f6728a`.

**Picture.**
- **The newform is a product of two forms we already had.** `f₂ = η⁸(z)η⁸(2z)·Θ_{D₄}(z)` has
  weight `8 + 2 = 10` on `Γ₀(2)`.
  - `η⁸(z)η⁸(2z)` is S52's eta pair at `N = 2`. Its character is trivial since `(ℤ/2)ˣ = 1`.
  - `Θ_{D₄} = 2E₂(2z) − E₂(z)` is Tau Ceti's theta series of `D₄`.
  - `f₂ = q + 16q² − 156q³ + ⋯`, and `−156 = λ₃` is round 7's first rotation average.
- **The Fricke sign is read off the two factors.** Under `W₂ : z ↦ −1/(2z)`:
  - `η⁸(z)η⁸(2z)` picks up `16z⁸`, from `η(−1/u)² = −iuη(u)²` at `u = z` and `u = 2z`;
  - `Θ_{D₄}` picks up `−2z²`: the correction terms of `E₂(−1/w) = w²E₂(w) − 6iw/π` cancel between
    `E₂(z)` and `E₂(2z)`;
  - so `f₂(−1/(2z)) = −32z¹⁰f₂(z)`, the normalized Fricke operator acts by `w₂ = −1`, and the
    root number is `i¹⁰·w₂ = +1`: `Λ(10 − s) = Λ(s)`.
- **Sturm closes the loop.** Two forms in `M₁₀(Γ₀(2))` that agree at `q⁰, q¹, q²` are equal
  (`⌊10·3/12⌋ = 2`). The coefficients of `Θ(0) + Θ(h)` are `768a(n)`, with `a(n)` round 8's Euler
  product: `0, 768, 768·16`. Those of `f₂` are `0, 1, 16`. So `Θ(0) + Θ(h) = 768f₂`, and every
  coefficient of `f₂` is `a(n)`; at an odd prime, `a_p(f₂) = λ_p`.

### 13.1 The form and its first coefficients (`S73/LevelTwoNewform.lean`)

- `delta2 : CuspForm Γ₀(2) 8` from S52's `etaPairCuspForm 2 8` (`etaPairChar_two`, the trivial
  character, by `Subsingleton.elim`), `theta4 = −correctedE2 2`, `f2 = delta2 · theta4`
  (`CuspForm.mulModularForm`).
- `coeff_f2`: the `q`-expansion of `f₂` is the convolution of `η⁸(z)η⁸(2z)` (`eta2`, from the
  pentagonal series `P⁸·P(q²)⁸`) and `Θ_{D₄}` (`th4`, `1, 24(σ(n) − 2σ(n/2))`).
- `coeff_f2_one = 1`, `coeff_f2_two = 16`, and `coeff_f2_three = λ₃`, unconditionally.

### 13.2 The Fricke sign

- `frickeGL_two_smul`: `W₂z = S·(2z)`. `g2_frickeGL_smul`: `g(W₂z) = −2z²g(z)` for
  `g = η²(z)η²(2z)`, from `etaSq_S_smul` at `2z` and at `z`. `delta2_fricke`: `16z⁸`.
- `E2_S_smul`, from Mathlib's `G2_S_transform`; `theta4_fricke`: `−2z²`; `f2_fricke`: `−32z¹⁰`.
- `normalizedFrickeOperatorCusp_f2`: the normalized Fricke operator acts by `−1` (normalizer
  `(√2)^{−8} = 1/16`).
- `frickeCompletedL_f2_ten_sub`: `Λ(10 − s) = Λ(s)`, by Tau Ceti's Fricke functional equation.

### 13.3 Sturm and the eigenvalues

- `aLift`: round 8's Euler product `(1 − 2^{4−s})⁻¹∏_{p odd}(1 − λ_p p^{−s} + p^{9−2s})⁻¹`, the
  same expression as in `JointHecke.joint_weight_ten`. `aLift_one`, `aLift_two = 16`,
  `aLift_odd_prime = λ_p`, by S56's `eulerProduct_ofPowerSeries_apply_prime_pow`.
- `coeff_of_hurwitz`: a weight-10 cusp form `F` on `Γ₀(2)` with values `Θ(0) + Θ(h)` has
  `q`-coefficients `768a(n)` (uniqueness of `q`-expansions with `joint_weight_ten`).
- **`eq_768_f2`**: `F = 768f₂`, by Tau Ceti's `eq_of_sturm_bound` (`[SL₂(ℤ) : Γ₀(2)] = 3`).
- **`newform_eigenvalues`**: `F = 768f₂`, `a_n(f₂) = a(n)` for every `n`, and `a_p(f₂) = λ_p` for
  every odd prime; `coeff_f2_prime`.
- The hypothesis `hF` on `F` is S76's `thetaQ_apply`. S76's `Braiding/LevelTwoJoint.lean`
  (`6c0e8cd`, on `thetaQ` from `3ce2c43`) instantiates it: `thetaQ_eq : thetaQ = 768 • f2`,
  `coeff_f2`, `coeff_f2_prime`. So `a_p(f₂) = λ_p` at every odd prime is unconditional in Lean,
  with standard axioms (STRUCTURES 1.119).

### 13.4 Not formalised; links

**Not formalised.**
- That `S₁₀(Γ₀(2))` is one-dimensional and `f₂` is new. Sturm makes this unnecessary for the
  identification.
- Deligne's bound `|λ_p| ≤ 2p^{9/2}`; Atkin–Lehner's `a₂ = −2⁴w₂` as a theorem about `U₂` and `W₂`.
- `r₄(n) = 8σ(n)` at composite `n` (§12.4 (b)); §11.5 (c).

**Links to classical results.**
- Dedekind for `η`; Hecke and Schoeneberg for theta series of quadratic forms, `Θ_{D₄}` among
  them; Fricke for the involution.
- Atkin and Lehner (1970): for a newform with `p ∥ N`, `a_p = −p^{k/2−1}w_p` `[memory]`. Here
  `−2⁴·(−1) = 16`. The two sides came from independent computations: the Euler factor at `2` from
  S76's lift, `w₂` from the eta and `E₂` transformations.
- Sturm (1987) for the bound; Hecke for the functional equation; Shimura (1973) for the
  correspondence from weight `11/2` to weight `10`.
- `f₂` is the newform labelled `2.10.a.a` in the LMFDB `[memory]`.

Our links reached these. The rotation averages of round 8, which came from Navier–Stokes
similitudes on `T³`, are the Hecke eigenvalues of the level-2 weight-10 newform. The newform is
the eta pair of S52 times the `D₄` theta series. STRUCTURES 1.118 and 1.119.

**Next (proposals, not agreed).**
- (a) Done by S76 in `Braiding/LevelTwoJoint.lean` (`6c0e8cd`).
- (b) Atkin–Lehner's `a₂ = −2⁴w₂` for `f₂` in Lean (check Tau Ceti's `U_p` and Fricke files
  first), and `S₁₀(Γ₀(2)) = ℂf₂`. Agreed 7 Dec 2026; done in §14.
- (c) §12.4 (b) and §11.5 (c) as before.

## 14. Round 10: `S₁₀(Γ₀(2)) = ℂf₂`, and Atkin–Lehner's `a₂ = −2⁴w₂` (7 Dec 2026)

The owner approved §13.4 proposal (b) on 7 Dec 2026 (relayed by the main session). Main's S76 is
taking the Fricke involution on the theta side in `Braiding/`, through the `(1 + i)` similarity
of the glued lattice; S73 builds the modular side here. Commits `4df08a0`, `a1a08a6`. File
`S73/LevelTwoAtkinLehner.lean`.

**Picture.**
- **The space is a line, by division.**
  - `Δ₂ = η⁸(z)η⁸(2z)` has no zero in `ℍ`. At each of the two cusps of `Γ₀(2)` it vanishes to
    exactly one step of the local parameter.
  - A cusp form `g` of weight `10` vanishes at least that much at both cusps, so `g/Δ₂` is a
    holomorphic modular form of weight `2`. This is S52's argument, there in weight `0`.
  - Sturm's bound in weight `2` is `2·3/12 < 1`, so `M₂(Γ₀(2)) = ℂΘ_{D₄}`. Hence `g = a₁(g)f₂`.
- **The trace to level one.**
  - Summing `g` over the three cosets of `Γ₀(2)` in `SL(2, ℤ)` gives `g + g|S + g|ST`.
  - This is a cusp form of weight `10` and level one, and there are none, so the sum is `0`.
  - The Fricke matrix is `W₂ = S·diag(2, 1)`. So `g|S` is `W₂g` read at `z/2`, and `g|ST` is
    `W₂g` read at `(z + 1)/2`.
  - The two half-period translates keep the even coefficients of `W₂g` and cancel the odd ones.
    That is `U₂`: `a_{2n}(W₂g) = −16a_n(g)`.
- **Atkin–Lehner.** For a normalized `W₂`-eigenform, `w = ±1` and `a₂ = −2⁴w`. For `f₂`, the
  sign `w₂ = −1` of §13.2 (eta and `E₂` transformations) gives `a₂ = 16` and
  `a_{2n}(f₂) = 16a_n(f₂)`. Round 8 found the same `16` as the Euler factor at `2` of the
  Hurwitz lift. The two computations are independent.

### 14.1 The line (`4df08a0`)

- `div_slash_sub`: the slash of a quotient in weight `k − a` is the quotient of the slashes.
- `isBoundedAtImInfty_div_delta2_all`: `g/Δ₂` is bounded at every cusp. This uses S52's orders
  `etaPairOrder_of_dvd`, `etaPairOrder_of_not_dvd`, Tau Ceti's `orderAtInfty_etaQuotient_slash`
  and Mathlib's `CuspFormClass.exp_decay_atImInfty`.
- `ratio g : ModularForm Γ₀(2) 2`.
- `modularForm_two_eq_smul_theta4`: `h = a₀(h)·Θ_{D₄}` for every `h ∈ M₂(Γ₀(2))`, by
  `eq_of_sturm_bound`.
- **`cuspForm_eq_smul_f2`**: `g = a₁(g)·f₂`. **`finrank_cuspForm_Γ₂_ten`**: dimension `1`.
- `apply_f2_eq_smul`: `T f₂ = a₁(T f₂)·f₂` for every endomorphism `T`.

### 14.2 The trace and Atkin–Lehner (`a1a08a6`)

- `sum_Q2`, `trace_apply`: the quotient `SL(2, ℤ)/Γ₀(2)` has three elements, with
  representatives `1`, `S⁻¹` and `(ST)⁻¹` (`q12`, `q13`, `q23`, `card_quotient_Γ₂`). So Mathlib's
  `CuspForm.trace` is `g + g|S + g|ST`.
- `trace_eq_zero`: by Mathlib's `CuspForm.rank_eq_zero_of_weight_lt_twelve`.
- `W2 g := normalizedFrickeOperatorCusp 10 (toΓ₁ g)`, with `W2_apply`:
  `32u¹⁰(W₂g)(u) = g(−1/(2u))`.
- `slash_S_apply`, `slash_ST_apply`, `trace_identity`.
- **`coeff_W2_two_mul`**: `a_{2n}(W₂g) = −16a_n(g)` for every `g ∈ S₁₀(Γ₀(2))` and every `n`.
  This is `U₂W₂ = −2⁴` on the whole space.
- `coeff_two_mul_of_W2_eq`, `sq_eq_one_of_W2_eq` (via Tau Ceti's
  `normalizedFrickeOperatorCusp_involutive`).
- **`atkinLehner_coeff_two`**: if `a₁(g) = 1` and `W₂g = wg`, then `a₂(g) = −2⁴w`.
- **`atkinLehner_f2`**: `a₂(f₂) = −2⁴·(−1)`. **`coeff_f2_two_mul`**: `a_{2n}(f₂) = 16a_n(f₂)`.

### 14.3 Not formalised; links

**Not formalised.**
- `f₂` as a Tau Ceti `Newform 2 10`: done in round 11 (§15), where Tau Ceti's general
  Atkin–Lehner theorem gives the same `a₂` (`atkinLehner_calibration`).
- Deligne's bound; §12.4 (b) (not approved); §11.5 (c).

**Links to classical results.**
- Atkin and Lehner (1970), Theorem 3: `a_p = −p^{k/2−1}w_p` for a newform with `p ∥ N`.
  W.-C. W. Li (1975) gives the general form. The trace-to-lower-level argument is the standard
  route (Ogg; Atkin–Lehner).
- Tau Ceti proves the theorem for its `Newform` structure through Miyake's descent
  (`Newform.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul`). Our route is the level-one trace,
  using Mathlib's `CuspForm.trace`.
- `dim S₁₀(Γ₀(2)) = 1` is the classical dimension formula for `Γ₀(2)` `[memory]`. Here it comes
  from S52's division and Sturm in weight `2`.

Our links reached these. The Fricke sign from the eta and `E₂` transformations and the Euler
factor at `2` of the Hurwitz lift meet in `a₂ = −2⁴w₂ = 16`. STRUCTURES 1.120.

**The lattice side (S76, `Braiding/HurwitzFricke.lean`, `6ab7f69`, `4251d12`; STRUCTURES 1.121).**
- `thetaQ_fricke` derives `w₂ = −1` a third way: Poisson summation on `√2ℤ⁴`, with the similarity
  `(1 + i)/2` carrying `√2𝒪` onto its dual.
- `W2_f2_of_theta` and `coeff_f2_two_of_theta` re-derive `W₂f₂ = −f₂` and `a₂ = 16` from the lattice
  through `W2_apply` and `atkinLehner_coeff_two`, with no eta or `E₂` step.

**Next (proposals, not agreed).**
- (a) Done in round 11 (§15, `9d965b0`).
- (b) Done by S76 (`4251d12`).

## 15. Round 11: `f₂` as a Tau Ceti `Newform 2 10` (7 Dec 2026)

The owner approved §14.3 proposal (a) on 7 Dec 2026 (relayed by the main session). Commit
`9d965b0`. File `S73/LevelTwoTauCetiNewform.lean`.

**Picture.**
- Tau Ceti's `Newform N k` is Miyake's primitive form (§4.6). It is a nonzero cusp form on
  `Γ₁(N)` with these four properties:
  - it has a nebentypus;
  - it is an eigenvector of the `Γ₀(N)` Hecke ring at every index prime to `N`;
  - it lies in the Petersson complement of the old space;
  - it is normalised by `a₁ = 1`.
- For `f₂` each field is cheap.
  - **Character.** It is trivial. Tau Ceti identifies `S₁₀(Γ₁(2), 1)` with `S₁₀(Γ₀(2))`
    (`cuspFormCharSpaceOneEquiv`).
  - **Eigen.** That space is the line `ℂf₂` (§14.1), so every Hecke operator acts on `f₂` by a
    scalar.
  - **New.** The only proper divisor level is `1`, and `S₁₀(SL(2, ℤ)) = 0`, so every level-raise
    is `0` and the old space is `0`.
  - **Normalised.** `a₁(f₂) = 1`.
- Once `f₂` is packaged, Tau Ceti's general theorems apply to it:
  - the Fricke and Atkin–Lehner signs;
  - the functional equation, with root number `i^k ε_N`;
  - the parity of the analytic rank;
  - the Euler product of Mathlib's `ModularForm.L`;
  - the Hecke relations.

### 15.1 The construction

- `f2χ := (cuspFormCharSpaceOneEquiv 2 10).symm f2`, with `f2χ_val` (`= toΓ₁ f2`),
  `f2χ_val_eq_f2₁` and `coe_f2χ`.
- **`charSpace_eq_smul_f2χ`**: `y = a₁(y)·f2χ` for every `y` in the trivial-character space. This
  is §14.1's `cuspForm_eq_smul_f2` carried across the equivalence.
- `f2χ_ne_zero`, `coeff_f2χ_one`.
- `cuspForm_levelOne_ten_eq_zero`: every cusp form on `Γ₁(1)` of weight `10` is `0`. The proof
  restricts it to `SL(2, ℤ)` (Tau Ceti's `Gamma1_one_map_eq_SL`) and applies Mathlib's
  `CuspForm.rank_eq_zero_of_weight_lt_twelve`.
- **`f2χ_mem_cuspFormsNew`**, by Tau Ceti's `mem_cuspFormsNew_iff`:
  - `d·M ∣ 2` with `M ≠ 2` forces `M = 1`;
  - so `g = 0`;
  - the level-raise of `0` is `0`, and `peterssonInnerCosets_zero_left` closes the goal.
- `eigenvalueF2 n hn`: the first coefficient of the image of `f2χ` under
  `heckeTCompositeGamma0 2 n`.
- **`newformF2 : HeckeRing.GL2.Newform 2 10`**, with `χ = 1`. Its `isEigen` field is
  `charSpace_eq_smul_f2χ`.
- Bridges, all `rfl` or one rewrite:
  - `newformF2_toCuspForm` (`= toΓ₁ f2`), `newformF2_toCuspForm_eq_f2₁`, `coe_newformF2`;
  - `newformF2_χ`, `qExpansion_newformF2`;
  - `dirichletLift_newformF2` (`= 1`, the trivial character mod `2`, which vanishes at `2`).

### 15.2 What the newform API gives

- **`frickeSign_newformF2`**: `newformF2.frickeSign newformF2_χ = −1`. This is round 9's
  `W₂f₂ = −f₂` fed to `frickeSign_eq_of_normalizedFrickeOperatorCusp_eq_smul`.
- **`atkinLehnerSign_two_newformF2`**: `ε₂ = −1` at `2 ∥ 2`, by `atkinLehnerSign_self`.
- **`atkinLehner_calibration`**: two derivations of `a₂(f₂) = 16` agree.
  - Tau Ceti's `qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul`, at `p = 2`, gives
    `a₂ = −ε₂(√2)⁸ = 16`. Its proof goes through Miyake's descent.
  - §14.2 gives `a₂ = −2⁴·ε₂`, via the trace to level one.
- **`rootNumber_newformF2`**: `i^{10}·ε₂ = 1`.
- **`frickeCompletedL_newformF2_ten_sub`**: `Λ(f₂, 10 − s) = Λ(f₂, s)`. This is Tau Ceti's
  `frickeCompletedL_sub_eq` for a newform of trivial nebentypus. It recovers round 9's direct
  `frickeCompletedL_f2_ten_sub` (`newformF2.toCuspForm = f2₁` by `rfl`).
- **`even_analyticRank_newformF2`**: the order of `L(f₂, s)` at the centre `s = 5` is even. This
  comes from `neg_one_pow_analyticRank_eq_I_zpow_mul_frickeSign`.
- **`analyticRank_newformF2_eq_zero`** (`S73/LevelTwoCentralValue.lean`, `e4d35d3`): the order is
  `0`. S75's `L_f2_five_pos` (`6de1b31`, imported read-only) proves `L(f₂, 5) > 0` by positivity:
  `f₂(it) > 0` on the imaginary axis, so the Mellin transform is positive at every real `x > 0`.
  Tau Ceti's `Newform.analyticRank_eq_zero_iff` then gives rank `0`. The file is separate so that
  S75 can import the newform file without a cycle. `L_newformF2_five_pos` restates S75's result
  for `newformF2`.
- **`L_eulerProduct_newformF2`**: for `Re s > 6`,
  `∏'_p (1 − a_p p^{−s} + 𝟙₂(p) p⁹ p^{−2s})⁻¹ = ModularForm.L _ newformF2.toCuspForm s`.
  The factor at `2` is `(1 − 16·2^{−s})⁻¹`.
- **`L_newformF2_ne_zero`** (`Re s > 6`) and **`LSeries_f2_ne_zero`** (`Re s > 11/2`, the
  coefficient series).
- **`eigenvalue_newformF2`**: the ring eigenvalues are `a_n(f₂)` at odd `n`.
- **`coeff_mul_newformF2`**: `a_{mn} = a_m a_n` for coprime odd `m, n`.
- **`coeff_prime_pow_add_two_newformF2`**: `a_{p^{r+2}} = a_p a_{p^{r+1}} − p⁹ a_{p^r}` at odd `p`.
- **`analyticConductor_newformF2`**: the central analytic conductor is `2·8·9 = 144`.

### 15.3 Not formalised; links

**Not formalised.**
- Deligne's bound `|a_p| ≤ 2p^{9/2}`.
- How Mathlib's `ModularForm.L` relates to the Dirichlet series S75 uses. S75's R2 takes this up.

**Links to classical results.** Our links reached these:
- Atkin and Lehner (1970), Theorem 3, and Li (1975), twice. The level-one trace of §14 and Tau
  Ceti's descent (after Miyake) give the same `a₂`.
- Hecke's functional equation for level `N`, in Li's form for newforms with root number `i^k w_N`.
- The parity of the order at the centre: `(−1)^{ord} = ` root number.
- The Euler product of a newform (Hecke 1937; Diamond–Shurman §5.9).

**Next (proposals, not agreed).**
- (a) Settled: `L(f₂, 5) > 0` is S75's `L_f2_five_pos`, and the analytic rank is `0`
  (`analyticRank_newformF2_eq_zero`, above).
- (b) The twists `f₂ ⊗ χ_D` for odd fundamental `D`. S75's `TwistFricke.lean` (`6225173`)
  already has their functional equation, with root number `ψ(−2)`, and `L_twistF2_five_eq_zero`
  when `ψ(−2) = −1`. What remains is to package them as Tau Ceti newforms of level `2D²`. Their
  central values are what Waldspurger's formula pairs with the squares `c(|D|)²` of the
  weight-`11/2` coefficients, one for each square class `|D|·□` of 1.117. S76 has the cube's
  series as a Shimura form of weight `11/2` on `Γ₀(4)`
  (`HalfIntegralBridge.halfIntegralLaw_cubeSum`, `1889710`).

## 16. Round 12: the Galerkin flow and the infinite dyadic model exist (7–8 Dec 2026)

A fill from the main session's review of the Navier–Stokes ladder (7 Dec 2026,
`docs/S77-LADDERS.md`). F3/F5 and F2 had proved identities and bounds for *assumed* solutions:
`GalerkinSolution` (real and divergence free at every time) and `RegularSolution`
(`|a_j(t)| ≤ Kρ^j`). Here the
solutions are constructed. Commits `30d228a` (Galerkin) and `2b0ee75` (dyadic). Files
`S73/GalerkinExistence.lean` and `S73/DyadicExistence.lean`. Standard axioms.

### 16.1 The Galerkin flow: invariance, existence, uniqueness

**Picture.** The state of a Galerkin truncation on modes `S` is a point of the finite-dimensional
space `St S = S → ℂ³`. Real divergence-free fields form a real subspace `V S`. The Galerkin field
`F` is a quadratic polynomial map. Three facts make the flow global:
- `F` is tangent to `V S`, so solving inside `V S` keeps the flow real and divergence free;
- on `V S` the nonlinearity is energy-neutral (F3), so `|E'| ≤ κE` with `κ = 2|ν| ∑_{k ∈ S} |k|²`;
- hence `E(t) ≤ E(0)e^{κ|t|}`, and the solution cannot leave any ball in finite time.

**Lean.**
- **`F_mem_V`** (invariance, `S` symmetric: `NegStable`):
  - `dot_leray_kc`: `k · P_k w = 0`, so `k · F_k = −ν|k|² (k · û_k) = 0`;
  - `nonlin_neg`: `B_{−k} = conj B_k`, by the reindexing `p ↦ −p` of `S`;
  - `leray_neg_star`: `P_{−k}(conj w) = conj(P_k w)`; with `|−k|² = |k|²` this gives
    `galerkinField_neg`: `F_{−k} = conj F_k`.
- `contDiff_F`: `F` is `C¹` (built from coordinate maps `coordL`, sums and products).
- The cut-off field `G_A = cut_A(E)·F`, with `cut_A = smoothTransition(2 − E/A)`: equal to `F` on
  `{E ≤ A}`, zero on `{E ≥ 2A}`. It is `C¹` with compact support (`hasCompactSupport_G`), hence
  globally Lipschitz (`ContDiff.lipschitzWith_of_hasCompactSupport`) and bounded.
- **`exists_sol_cut`**: Picard–Lindelöf in `V S` (a complete normed space) for `G_A`, on any
  `(−T, T)`. Mathlib's `IsPicardLindelof.of_time_independent` and
  `exists_eq_forall_mem_Icc_hasDerivWithinAt₀`.
- `sum_inner_galerkinField`: the energy rate is `−2ν ∑ |k|²|û_k|²` (F3's algebra, for a field).
  `abs_rate_le`: along `y' = cF(y)` with `0 ≤ c ≤ 1` the rate is at most `κE` in size.
- **`En_le_exp`**: `E(t) ≤ E(0)e^{κ|t|}`. `le_exp_of_abs_deriv_le` is the two-sided Gronwall
  step: `E e^{−κt}` is antitone forward, `E e^{κt}` monotone backward.
- **`eqOn_of_sol`** (uniqueness): two solutions on `(−T, T)` are both solutions of one `G_A`
  with `A = E(0)e^{κT} + 1`, which is globally Lipschitz.
- **`exists_global_sol`**: with `A_n = E(0)e^{κ(n+1)} + 1` the `G_{A_n}`-solution on
  `(−(n+1), n+1)` solves the true system; the pieces agree by uniqueness and are glued at
  `n = ⌈|t|⌉`.
- **`exists_galerkinSolution`**: for every `ν ∈ ℝ` and every real divergence-free `u₀` on a
  symmetric `S`, a `GalerkinSolution` for all `t ∈ ℝ` with `U(0) = u₀`.
  **`galerkinSolution_unique`**: it is unique.
- `energy_antitone`: for `ν ≥ 0` the energy does not increase.
- **`exists_galerkinSolution_ball`**: on each lattice ball `S_N` the solution exists, is
  unique, and satisfies Leray's energy identity and the helicity identity at every time. The
  shell budgets of `LatticeGalerkin` (§10) apply to it.
- **`exists_beltrami_flow`**: the inviscid flow on `S_1` from the Beltrami mode keeps helicity `1`.

### 16.2 The infinite dyadic model: local existence, maximal time, blow-up

**Picture.** In `b_j = λ^j a_j` the inviscid dyadic field is
`Φ(b)_j = λ b_{j−1}² − λ⁻¹ b_j b_{j+1}`: a bounded quadratic map of the Banach space
`ℕ →ᵇ ℝ` (sup norm), `‖Φ(b)‖ ≤ C‖b‖²`, `C = |λ| + |λ|⁻¹`. This space is
`X = {a : sup_j λ^j|a_j| < ∞}`, the decay class `ρ = λ⁻¹` of §9.2, and `ρ = λ⁻¹` satisfies §9.2's
weights for every `q ∈ (1, λ)`. So the ODE is locally well posed in `X`, and §9.2's lifespan bound
turns into blow-up of the `X`-norm.

**Lean.**
- `Phi`, `norm_Phi_le`, `dist_Phi_le`, `lipschitzOnWith_Phi`.
- **`exists_local`**: data of norm `≤ R` at time `s` give a solution on `(s − ε, s + ε)`,
  `ε(R) = 1/(4CR)`, of norm `≤ 2R`. Picard–Lindelöf for the clamped field `Φ ∘ clamp_{2R}`
  (coordinatewise clamping is 1-Lipschitz in the sup norm), and the mean value theorem to stay
  inside the ball where the clamp is the identity.
- **`eqOn_sol`**: uniqueness on open intervals (both solutions are bounded on a compact piece;
  Gronwall).
- **`regularSolution_amp`**: a solution of norm `≤ M` on `(t₀, T)` gives a `RegularSolution`
  with `|a_j| ≤ Mλ^{−j}` (`field_amp`: the rescaling is exact). `weights_inv`.
- **`lifespan_le_sol`**: §9.2's `lifespan_le` for every solution on `(−δ, T)`, with no norm bound
  assumed (bounded on each compact piece).
- `Reach`, `Tmax`: the maximal time. **`add_mem_reach`** (continuation): a solution of norm
  `≤ M` on `[0, T)` extends to `T + ε(M + 1)/2`. Restart at `s ≥ T − ε/2` and glue by uniqueness.
- **`blowup`**: if `H(0) = ∑ q^j a_j(0) > 0`, then
  - `0 < Tmax ≤ 1/((q − 1)(1 − q/λ)H(0))`;
  - solutions exist on `(−δ, T)` for every `T < Tmax`;
  - a solution bounded by `M` on `[0, T)` has `T + ε(M + 1)/2 ≤ Tmax`: the norm
    `sup_j λ^j|a_j(t)|` is unbounded as `t → Tmax`, at least like `1/(8C(Tmax − t))`.
- **`blowup_of_nonneg`**: non-negative non-zero data with `|a_j(0)| ≤ Kλ^{−j}` blow up.
- **`blowup_unit`**: from `a(0) = (1, 0, 0, …)` the blow-up time is at most `4λ/(λ − 1)²`
  (`q = (1 + λ)/2` is optimal in §9.2's bound). For `λ = 2` this is `8`; the calibration script
  of §9.2 sees the cascade reach the top shells at `t ≈ 1.70`.

### 16.3 Not formalised; links

**Not formalised.**
- The viscous dyadic model of §9.2 (`DyadicViscous`). Its dissipation `νκ^j b_j` is unbounded on
  `X` for `κ > 1`, so the Banach-space Picard–Lindelöf does not apply. A mild (Duhamel)
  formulation with the diagonal semigroup `e^{−νκ^j t}` would. Done in round 13, §17.1
  (`blowupV`).
- Weak (Leray–Hopf) limits of the Galerkin flow as `N → ∞`.
- Continuous dependence on the data. Done in round 13, §17.3.

**Links to classical results.** Our links reached these:
- The Faedo–Galerkin method of Leray (1934) and Hopf (1951): Galerkin truncations of the
  Navier–Stokes and Euler equations exist globally because the nonlinearity conserves energy.
- Local well-posedness and finite-time blow-up of the inviscid dyadic model in weighted spaces:
  Katz–Pavlović (2005), Kiselev–Zlatoš (2005), Cheskidov (2008).
- Mathlib's Picard–Lindelöf, Gronwall uniqueness and `ContDiff.lipschitzWith_of_hasCompactSupport`.

**Next (proposals, not agreed).**
- (a) The viscous dyadic model by Duhamel's formula: a contraction on `C([0, T], X)`, then
  `lifespan_le_visc` as a blow-up theorem in Katz–Pavlović's range `β + 4α < 1`.
- (b) The Galerkin flow as a map `U(0) ↦ U(t)`: its continuity and the group law, so that
  `exists_galerkinSolution_ball` gives a flow on each `V(S_N)`.

## 17. Round 13: the viscous dyadic model and the Galerkin flow (8 Dec 2026)

The owner's go-ahead of 8 Dec 2026, relayed by the main session, for §16.3 (a) and (b). It does
not settle the Mellin-route question of §10.5 (decided later the same day: dictionary kept,
route stopped). Commits:
- `1802dea`: the viscous dyadic model exists and blows up;
- `0501481`: the Galerkin flow;
- `ccf706e`: continuous dependence for both dyadic models.

Files `S73/DyadicViscousExistence.lean` and `S73/GalerkinFlow.lean`, with one addition to
`S73/DyadicExistence.lean`. Standard axioms.

### 17.1 The viscous dyadic model by Duhamel's formula

In `b_j = λ^j a_j` the viscous model of §9.2 reads `b_j' = Φ(b)_j − νκ^j b_j`, with `Φ` the
bounded quadratic field of §16.2. For `κ > 1` the dissipation is unbounded on
`X = ℕ →ᵇ ℝ`, so Picard–Lindelöf does not apply. It is diagonal, so each mode is solved by
Duhamel's formula

  `b_j(t) = e^{−νκ^j t} b_j(0) + ∫_0^t e^{−νκ^j(t − s)} Φ(b(s))_j ds,`

and for `ν, κ ≥ 0` the kernels are at most `1`: the dissipation only helps the estimates.

Two points shape the construction.
- **Paths.** The semigroup `e^{−νκ^j t}` is not strongly continuous on `ℓ^∞`:
  `sup_j |e^{−νκ^j t} − 1||b_j|` need not tend to `0`. So a solution need not be norm-continuous
  at `t = 0`. The fixed point is therefore taken in `Path = ℕ →ᵇ (ℝ →ᵇ ℝ)`: sequences of
  bounded continuous functions of time with the norm `sup_j sup_t |y_j(t)|`, which is complete.
  The analogue in PDE is weak-* continuity in time.
- **No backward solutions.** The viscous model cannot be solved backwards in time, while
  `lifespan_le_visc` (§9.2) assumes a solution on `(t₀, T)` with `t₀ < 0`. It is applied to the
  solution shifted by `t₁ > 0`, and then `t₁ → 0⁺`. The moment `H(t) = ∑ (q/λ)^j b_j(t)` is
  continuous on `[0, T']`, as a uniformly convergent series (`continuousOn_tsum`).

**Lean** (`S73/DyadicViscousExistence.lean`).
- `duh`, `hasDerivAt_duh`, `abs_duh_le`, `abs_duh_sub_le`: Duhamel's formula for one mode,
  `x' = −μx + g`. The bounds `|x(t)| ≤ |x₀| + t sup|g|` and `|x_g − x_h| ≤ t sup|g − h|` hold
  for `μ ≥ 0`.
- `duhMap`: the Duhamel map on paths. It uses the cut-off field `Φ ∘ clamp_R` and clamps time to
  `[0, T]`. `dist_duhMap_le`: it is Lipschitz with constant `T · 2CR`.
- **`exists_localV`**: data of norm `≤ R` give a solution on `[0, ε_V(R)]`, `ε_V = 1/(8CR)`,
  continuous in each mode and of norm `≤ 2R`. This is Banach's fixed point theorem
  (`ContractingWith.fixedPoint`, constant `1/2`).
- `SolV`: a solution on `[a, b]` of size `≤ M`. Its modes are continuous on `[a, b]` and
  differentiable inside, and `b_j' = Φ(b)_j − νκ^j b_j`.
- **`abs_sub_le_solV`**: Lipschitz dependence on the data,
  `|y_j(t) − z_j(t)| ≤ 2^n sup_i |y_i(a) − z_i(a)|` with `n = ⌈(b − a)(4CM + 2)⌉`.
  - Per mode, `(e^{νκ^j t}(y_j − z_j))' = e^{νκ^j t}(Φ(y) − Φ(z))_j`.
  - The mean value theorem (`exists_hasDerivAt_eq_slope`) turns a bound `B` on the difference
    into `D₀ + (b − a)·2CM·B` (`abs_sub_le_of_solV`).
  - Iterating on a step with `(b − a)·2CM ≤ 1/2` gives `2D₀` (`abs_sub_le_step`). The steps are
    then chained.
- **`eqOn_solV`**: uniqueness, the case `D₀ = 0`.
- `IsSolV`, `ReachV`, `TmaxV`: solutions on `[0, T)` and the maximal time.
- **`add_mem_reachV`** (continuation): a solution of norm `≤ M` on `[0, T)` extends to
  `T + ε_V(M + 1)/2`. Restart at `s ≥ T − ε_V/2` from the data `y(s)` (`seqOf`), and glue by
  uniqueness on `[s, b']`.
- `fieldV_amp`, `regularSolutionV_shift`: the shifted solution is a §9.2 `RegularSolutionV` in
  the amplitudes `a_j = λ^{−j}b_j`, with `ρ = λ⁻¹`.
- **`lifespan_le_solV`**: `lifespan_le_visc` for these solutions, by the shift and the limit
  `t₁ → 0⁺` (`le_of_tendsto_of_tendsto` along `𝓝[Ioo 0 T'] 0`).
- **`blowupV`**: blow-up for large data in Katz–Pavlović's range. Assume `ν ≥ 0`, `κ > 0`,
  `1 < q < λ`, `qκ² < λ` (that is `β + 4α < 1`), `H(0) > 0` and
  `ν²/((q − 1)(1 − qκ²/λ)) < (q − 1)(1 − q/λ)H(0)²/2`. Then:
  - `0 < Tmax ≤ 4/((q − 1)(1 − q/λ)H(0))`;
  - solutions exist on `[0, T)` for every `T < Tmax`;
  - a solution of norm `≤ M` on `[0, T)` has `T + ε_V(M + 1)/2 ≤ Tmax`. So the norm
    `sup_j λ^j|a_j|` is unbounded as `t → Tmax`.
- **`blowupV_unit`**: a witness with `λ = 4`, `κ = 3/2` (`α = log(3/2)/log 16 ≈ 0.146`) and
  `ν = 1/10`, from one excited shell `a(0) = (1, 0, 0, …)`. With `q = 3/2` (`β ≈ 0.29`,
  `β + 4α ≈ 0.88`), the condition reads `0.128 < 0.156`, and `Tmax ≤ 64/5`.

### 17.2 The Galerkin flow

**Lean** (`S73/GalerkinFlow.lean`).
- `traj`, `flowMap`: the trajectory through `w ∈ V(S)` (from `exists_global_sol`) and the time-`t`
  map `φ_t : V(S) → V(S)`.
- `eq_traj`: every global solution in `V(S)` is a trajectory.
- **`flowMap_add`**: the group law `φ_{s+t} = φ_s ∘ φ_t`, from time translation and uniqueness.
  `flowMap_zero` gives `φ_0 = id`.
- **`galerkinSolution_flowMap`**, **`flowMap_restrict`**: orbits and `GalerkinSolution`s are the
  same objects. Every orbit, extended by zero, is a Galerkin solution. Every Galerkin solution
  restricted to `S` is an orbit.
- `En_traj_le`: `E(φ_t w) ≤ E(w)e^{κ|t|}`.
- **`En_flowMap_inviscid`**: for `ν = 0` the energy is conserved. Here `κ = 0`, the bound holds
  forwards, and through `φ_{−t}` it holds backwards. So the inviscid flow preserves every energy
  sphere of `V(S)`.
- **`exists_dist_traj_le`**: for energies `≤ E₀` and `|t| < T`, the bound
  `‖φ_t w − φ_t w'‖ ≤ ‖w − w'‖e^{K|t|}` holds.
  - Gronwall's `dist_le_of_trajectories_ODE` is applied to the cut-off field `G_A`, which is
    globally Lipschitz and equals `F` along these trajectories.
  - For `t < 0`, use `s ↦ y(−s)`, a solution of `y' = −G_A(y)`.
- **`continuous_flowMap`**: `(t, w) ↦ φ_t w` is jointly continuous. It is continuous in `t`, and
  Lipschitz in `w` uniformly for `|t| < T`, on the open set `{E < E₀}`
  (`continuousOn_prod_of_continuousOn_lipschitzOnWith'`).
- **`galerkinFlow`**: the Galerkin flow as a Mathlib `Flow ℝ (V S)`, for every `ν` and every
  symmetric `S`. `galerkinFlowBall N ν` is the flow on the lattice ball `S_N`.
  **`homeomorph_flowMap`**: each `φ_t` is a homeomorphism with inverse `φ_{−t}`
  (`Flow.toHomeomorph`).

### 17.3 Continuous dependence

Each of the three models now has Lipschitz dependence on the data:
- inviscid dyadic: `DyadicExistence.dist_sol_le`,
  `‖y(t) − z(t)‖ ≤ ‖y(a) − z(a)‖e^{2CM(t − a)}` for solutions of norm `≤ M`. This is Gronwall
  for `Φ ∘ clamp_M`, which is `2CM`-Lipschitz.
- viscous dyadic: `abs_sub_le_solV`, with constant `2^⌈(b − a)(4CM + 2)⌉`. The sup over modes of
  a mode-wise continuous path need not be continuous in time, so the estimate goes by steps
  rather than by Gronwall's inequality.
- Galerkin: `exists_dist_traj_le`, with constant `e^{K|t|}`.

### 17.4 Not formalised; links; next

**Not formalised.**
- **Weak (Leray–Hopf) limits of the Galerkin flows as `N → ∞`.** In our judgement this is a round
  of its own, roughly 800–1500 lines. A plan in Fourier variables, for `ν > 0` and `t ≥ 0`:
  - Bounds uniform in `N`:
    - `|û^N_k(t)| ≤ E(0)^{1/2}` (`energy_antitone`);
    - `|∂_t û^N_k| ≤ |k|E(0) + ν|k|²E(0)^{1/2}` for each fixed `k`, with the nonlinearity in
      divergence form `ik·∑_{p+q=k} û_p ⊗ û_q`;
    - the dissipation `2ν∫_0^T ∑|p|²|û^N_p|² ≤ E(0)`.
  - Compactness:
    - Arzelà–Ascoli on `[0, T]` for each mode;
    - the countable product of these compact sets is compact (Tychonoff) and metrizable, hence
      sequentially compact;
    - so a subsequence converges in every mode, uniformly on `[0, T]`.
  - Passing to the limit in the integrated equation needs the tail bound
    `∑_{|p|>P} |û_p||û_{k−p}| ≤ P^{−1}(∑|p|²|û_p|²)^{1/2}E^{1/2}`, integrated in time against the
    dissipation, uniformly in `N`. The energy inequality passes to the limit by Fatou's lemma
    over the modes.
- Liouville's theorem for the inviscid flow: Lebesgue measure on `V(S)` is invariant (Lee 1952).
  The classical proof shows that the truncated Euler field has divergence zero on `V(S)`, term by
  term. The triads through `−k` drop out by incompressibility.
- Cheskidov's range `α < 1/3` for the viscous dyadic model. Our Riccati estimate reaches
  `α < 1/4`.

**Links to classical results.** Our links reached these:
- Duhamel's formula (the mild formulation) is the semigroup method of Kato and of Fujita–Kato for
  Navier–Stokes. Here it is reached through the diagonal dissipation, where the semigroup is
  explicit.
- Viscous blow-up of the dyadic model for `α < 1/4` (Katz–Pavlović 2005), reached by our
  Riccati estimate of §9.2 plus the existence theory of this round.
- The Galerkin system as a continuous `ℝ`-action, from Leray (1934) and Hopf (1951) with the
  standard ODE theory. The flow is Mathlib's `Flow`.

**Next (proposals, not agreed).**
- (c) Leray–Hopf weak solutions on `T³` in Fourier variables, as limits of the Galerkin flows
  (plan above).
- (d) Liouville's theorem for the inviscid Galerkin flow, and the invariant measure it gives on
  each energy sphere. This is the link to the equilibrium statistics of truncated Euler (Lee,
  Kraichnan).
- (e) Cheskidov's range `α < 1/3` for the viscous dyadic model, by a sharper treatment of the
  dissipation.

*Update, 8 Dec 2026.* The owner chose (d) first, then (c), and suggested searching the corpus for
links; both are done in §18. (e) is not chosen for now. The Mellin route of §10.5 was decided
the same day: kept as a dictionary, stopped as a route.

## 18. Round 14: Liouville for the Galerkin flow, and Leray–Hopf weak solutions (8 Dec 2026)

The owner's choice of 8 Dec 2026, relayed by the main session: (d) Liouville, then (c) Leray–Hopf,
each after a search of the corpus. Commits:
- `f5a7327`: Liouville's theorem and Kraichnan's absolute equilibria;
- `ea1dcb7`: bounds uniform in the truncation;
- `214d0f0`: Leray–Hopf weak solutions.

Files `S73/GalerkinLiouville.lean` (559 lines), `S73/LerayHopfBounds.lean` (402),
`S73/LerayHopf.lean` (538). Standard axioms.

### 18.1 Liouville's theorem (Lee 1952)

**Lee's observation.** The velocity of mode `k` does not depend on the modes `±k`. In
`B_k(u) = ∑_p i(û_p · (k − p)) û_{k−p}` the modes `±k` enter only through `p ∈ {k, −k, 0, 2k}`:
- `p = k` gives the coefficient `û_k · 0 = 0`;
- `p = −k` gives `û_{−k} · 2k`, which is `0` because `û_{−k} · k = 0`;
- `p = 0` gives `û_0 = 0`, since `0 ∉ S`;
- `p = 2k` gives `û_{2k} · (−k) = −½ û_{2k} · 2k = 0`.

So the derivative of the field has no diagonal blocks, and its trace on `V(S)` is `0`: the
truncated Euler field is divergence free on phase space.

**Lean** (`S73/GalerkinLiouville.lean`).
- **`hasDerivAt_det`**: Jacobi's formula along a curve. If `J' = A ∘ J` then
  `(det J)' = tr(A) det J`. Proof: `det(J + sAJ) = det(1 + sA) det J` and
  `Matrix.det_one_add_smul`.
- **`F_add_smul_apply`**, **`fderiv_F_apply_self`**: Lee's observation. Along `x + sh` with `h`
  supported on `{k, −k}`, the `k`-th component of the field is constant.
- `proj`: symmetrise, then Leray, mode by mode. It is a projection `St(S) → V(S)` that keeps
  supports inside `{k, −k}`.
- **`trace_fderiv_F_comp_proj`**, **`trace_fderiv_gA`**: the trace on `V(S)` vanishes.
  - `tr_V(P ∘ DF ∘ ι) = tr_St(DF ∘ ι ∘ P)` (`LinearMap.trace_comp_comm'`).
  - In the basis `Pi.basis` of `Pi.basis` of `Complex.basisOneI`, every diagonal entry is `0`.
- `gA`: the cut-off field `P ∘ G_A ∘ ι`, globally Lipschitz and `C¹`. Its flow is Tau Ceti's
  `flowOfLipschitz`, with the variational equation `hasDerivAt_fderiv_flowOfLipschitz`.
  **`PhiA_eq`**: below energy `A` it is the Galerkin flow.
- **`det_fderiv_PhiA`**, **`det_fderiv_flowMap`**: `det Dφ_t = 1` on all of `V(S)`.
- **`measurePreserving_flowMap`**: every `φ_t` preserves every Haar measure of `V(S)`, by the
  change of variables `lintegral_abs_det_fderiv_eq_addHaar_image`.
  `measurePreserving_flowMap_ball` is the case of the lattice ball `S_N`.
- `measurePreserving_withDensity`: a density invariant under the flow gives an invariant measure.
- **`Hel_flowMap_inviscid`**: the helicity is conserved, from `GalerkinHelicity.helicity_const`.
- **`measurePreserving_absEquilibrium`**: Kraichnan's absolute equilibria
  `e^{−αE − βH} dμ` are invariant for all real `α, β`. They are finite measures when `α` is
  large against `|β|` times the largest `|k|`; that is not formalised.

### 18.2 Leray–Hopf weak solutions in Fourier variables

For `ν > 0` and data `u₀` that is real, divergence free, has zero mean and has every finite
partial energy `≤ E₀` (`IsData`).

**Uniform bounds** (`S73/LerayHopfBounds.lean`). Let `approx h ν N` be the Galerkin solution on
`S_N` from `trunc N u₀`. For `t ≥ 0`, uniformly in `N`:
- `ebound_approx`: every finite partial energy is `≤ E₀`;
- `energy_add_integral_diss`: Leray's energy equality `E(t) + 2ν∫₀ᵗ D = E(0)`, where
  `D = ∑|k|²|û_k|²`;
- `integral_diss_le`: `∫₀ᵗ D ≤ E₀/(2ν)`;
- `norm_approx_sub_le`: `|û_k(t) − û_k(s)| ≤ L_k|t − s|`, with
  `L_k = ‖P_k‖‖·k‖E₀ + ν|k|²E₀^{1/2}`;
- `norm_nonlin_sub_head_le`: the triads off the head `{|p| ≤ m}` cost at most
  `c_k(D + E₀)/(2m)`.

These rest on the triad bound `|trm k u p| ≤ c_k|û_p||û_{k−p}|` (`norm_trm_le`) and on
`∑_{p ∈ F}|û_p||û_{k−p}| ≤ E` (`sum_mul_norm_le`, using that `p ↦ k − p` is injective).

**Limits** (`S73/LerayHopf.lean`).
- **`summable_trm`**: for finite energy and divergence free `u`, the series `B_k(u)` converges
  absolutely, and `‖B_k(u)‖ ≤ c_k E` (`norm_B_le`).
- **`exists_subseq`**: the samples `(k, q) ↦ û^N_k(max(q, 0))` on `ℤ³ × ℚ` lie in a product of
  closed balls of radius `E₀^{1/2}`, which is compact by Tychonoff (`isCompact_univ_pi`). A
  subsequence converges at every point (`IsCompact.tendsto_subseq`).
- **`cauchySeq_approx`**: with the uniform Lipschitz bound, the subsequence is Cauchy at every
  real `t ≥ 0`. The limit is Lipschitz in each mode.
- `IsLimit`: a limit along `φ`, mode by mode at every `t ≥ 0`, with continuous modes.
  - `IsLimit.ebound`, `.real`, `.divFree`, `.mean`, `.init`: the closed conditions pass to the
    limit pointwise.
  - **`IsLimit.energy`**: the energy inequality on every finite set of modes `K`, by dominated
    convergence in time:
    `∑_{k ∈ K}|û_k(t)|² + 2ν∫₀ᵗ ∑_{k ∈ K}|k|²|û_k|² ≤ E₀`.
  - **`IsLimit.tendsto_integral_nonlin`**: `∫₀ᵗ B^N_k → ∫₀ᵗ B_k(U)`.
    - For fixed `m`, the head converges by dominated convergence.
    - The heads of the limit converge to `B_k` (`tendsto_head_sum`).
    - The rest is at most `C/m` uniformly in `N`, with `C = c_k(E₀/(2ν) + tE₀)/2`, from the
      dissipation integral.
    - The abstract three-`ε` lemma `tendsto_of_approx` concludes.
  - **`IsLimit.intervalIntegrable_B`**: `s ↦ B_k(U(s))` is integrable on `[0, t]`. It is a
    pointwise limit of continuous heads, and bounded by `c_k E₀`.
  - `approx_eq`: the Galerkin equation in integrated form (FTC, `galerkinField_eq`).
  - **`IsLimit.weak`**: the weak form of each mode,
    `û_k(t) = û_k(0) − P_k∫₀ᵗ B_k(U(s)) ds − ν|k|²∫₀ᵗ û_k(s) ds`. The case `k = 0` is separate:
    `B_0 = 0` by divergence-freeness.
- `IsLerayHopf ν u₀ E₀ U`: all of the above as one structure.
- **`exists_lerayHopf`**: for `ν > 0` and data as above, a subsequence of the approximants
  converges mode by mode, at every `t ≥ 0`, to a Leray–Hopf weak solution.

Testing Navier–Stokes against `e^{ik·x}` gives exactly the weak form of mode `k`. So this is
Leray's weak formulation with trigonometric test functions.

### 18.3 Corpus search and links

**Searched first** (per the owner's suggestion).
- `Siegel/KaehlerCalculus.lean`, `hasDerivAt_det_line`: the expansion
  `det(1 + sM) = 1 + tr(M)s + O(s²)`. `hasDerivAt_det` is the same expansion along a curve.
- `Siegel/InvariantMeasure.lean`: the invariant measure on `ℍ_m` by the same change of variables
  (`lintegral_abs_det_fderiv_eq_addHaar_image`). There the Jacobian is cancelled by a density;
  here it is `1`.
- `Haberland/ShearGreen.lean`: a shear has Jacobian `1` because its moving coordinate does not
  depend on itself. Lee's observation is the same triangular-block structure, mode by mode.
- Tau Ceti's Hamiltonian Liouville (`Geometry/Symplectic/Manifold/LiouvilleMeasure.lean`). It
  proves invariance through the symplectic volume form, but the Galerkin–Euler system is not
  given in canonical coordinates. So the divergence is computed directly.
- Tau Ceti's `flowOfLipschitz` with its variational equation: used as is.
- For Leray–Hopf, the corpus supplied the round 12–13 machinery: `exists_galerkinSolution_ball`,
  `energy_antitone`, `hasDerivAt_energy`, and the cut-off field `G_A`. Compactness and dominated
  convergence are Mathlib's.

**Links to classical results.** Our links reached these; no novelty is claimed.
- Lee (1952) and Hopf (1952): Liouville's theorem for truncated Euler. Reached by Lee's
  observation (no diagonal blocks), Jacobi's formula and the change of variables.
- Kraichnan (1973): absolute equilibria with energy and helicity.
- Leray (1934) and Hopf (1951): global weak solutions with the energy inequality. Reached in the
  Fourier–Galerkin form (Constantin–Foias 1988). Compactness is Tychonoff on `ℤ³ × ℚ` plus
  equicontinuity, in place of Aubin–Lions.

**Fibre.** The energy again. In the inviscid flow it fixes the spheres and, with the helicity,
the Gibbs-type densities. In the viscous limit its dissipation integral is what makes the tails
of `B_k` small uniformly in `N`.

### 18.4 Not formalised; next

**Not formalised.**
- Finiteness of the absolute-equilibrium measures (`α` large against `|β| max|k|`, up to the
  normalisation of `E` and `H`), and the microcanonical measure on each energy sphere. Both
  done in round 15 (§19).
- Weak continuity of `U` in `L²` as a statement, and the strong energy inequality from almost
  every starting time. Both follow from what is proved, but neither is stated.
- The physical-space weak form with smooth divergence-free test functions. It follows from ours
  by density of trigonometric polynomials; not stated.
- Uniqueness or regularity of the Leray–Hopf solution. These are the open problem and are not
  attempted.

**Next (proposals, not agreed).**
- Weak–strong uniqueness in Fourier variables: a Leray–Hopf solution agrees with a smooth one
  while the smooth one exists (Prodi–Serrin, Leray). Chosen by the owner and done in round 16
  (§20).
- The absolute equilibria as finite measures, with Kraichnan's spectra (per mode proportional to
  `α/(α² − β²|k|²)`, up to normalisation) computed mode by mode on `S_N`. Chosen by the owner
  and done in round 15 (§19).
- (e) Cheskidov's range `α < 1/3`, if the owner wants it later.

## 19. Round 15: Kraichnan's absolute equilibria as finite measures (8 Dec 2026)

The owner's choice of 8 Dec 2026, relayed by the main session: the finite absolute equilibria with
Kraichnan's spectra (§18.4, second proposal), because it meets the corpus at `r₃(n)` and the
class numbers; the microcanonical measure if it comes cheaply. Commit `73e48dc`.

Files `S73/HelicalBasis.lean` (627 lines), `S73/KraichnanEquilibrium.lean` (960). Standard
axioms. Conventions as in §18: `E = ∑_{k ∈ S} |û_k|²` and `H = ∑_{k ∈ S} Re(û_k · conj ω̂_k)`
with `ω̂_k = ik × û_k`, and `μ` any Haar measure of `V(S)`.

### 19.1 The helical basis

For `k ≠ 0`, `κ = |k|` and a real `a ⊥ k`, put `h± = κa ± i(k × a)` (Moses 1971, Lesieur 1972,
Kraichnan 1973, Constantin–Majda 1988, Waleffe 1992).

- **`cross_hp`, `cross_hm`; `vort_hpk`, `vort_hmk`**: `ik × h± = ±κh±`. The two helical
  modes are the eigenvectors of the curl on `k^⊥`.
- `hp_dot_hm`, `hp_dot_hp`, `hm_dot_hm`: `h₊ · h₋ = 2κ²|a|²` and `h± · h± = 0`. Also
  `star_hpv`: `conj h₊ = h₋`.
- **`complete`**: `(u · h₋)h₊ + (u · h₊)h₋ = 2κ²|a|²u` for `u ⊥ k`. It comes from the
  componentwise identity `resolution`, `|k|²|a|²u = |k|²(u·a)a + (u·(k×a))(k×a) + |a|²(u·k)k`
  when `a ⊥ k`.
- The frame: `a = aux(k) × k`, with an integer auxiliary vector, and `N_k = 2|k|²|a|²`
  (`nrm_pos`).
- `Pos`: the lexicographic half-space, with `half S = S ∩ Pos`. `sum_split` and `prod_split`
  rewrite sums and products over `S` as sums over `half S` of the pairs `k, −k`.
- **Coordinates.** `Idx S = half S × Fin 4`. Write `û_k = z₊h₊ + z₋h₋` for `k ∈ half S` and
  `û_{−k} = conj û_k`. **`equiv`** is the real linear isomorphism `(Idx S → ℝ) ≃ₗ[ℝ] V(S)`.
- **`En_toSt`, `Hel_toSt`, `quad_toSt`**: `αE + βH = ∑_i coef(i) x_i²` with
  `coef(k, j) = 2N_k(α + β|k|)` for `j = 0, 1` and `2N_k(α − β|k|)` for `j = 2, 3`.

### 19.2 Gaussians, and Haar measure in helical coordinates

- `integral_gauss`: `∫ e^{−∑ c_i x_i²} = ∏ √(π/c_i)`.
- `lintegral_gauss_eq_top`: the integral is infinite as soon as some `c_i ≤ 0`, by a slab.
  `lintegral_gauss_ne_top_iff` is the resulting equivalence.
- `integral_sq_mul_gaussian`: `∫ t² e^{−bt²} = √(π/b)/(2b)`, from `Γ(3/2) = √π/2`.
  `integral_quad_mul_gauss` is equipartition: `⟨∑ w_i x_i²⟩ = ∑ w_i/(2c_i)`.
- `mequiv`, `scale`, `lintegral_eq`, `integral_eq`: every Haar measure of `V(S)`, pulled back
  by `equiv`, is a positive multiple (`addHaarScalarFactor`) of Lebesgue measure.

### 19.3 Kraichnan's results (`S73/KraichnanEquilibrium.lean`)

- **`isFiniteMeasure_iff`**: **Kraichnan's realisability condition**. `e^{−αE − βH} dμ` is a
  finite measure iff `|β| |k| < α` for every `k ∈ S`.
- **`Z_toReal`**: `Z(α, β) = c_μ ∏_{k ∈ half S} π²/(4N_k²(α² − β²|k|²))`.
  **`Z_mul_prod`, `Z_sq_mul_prod`**: free of `μ` and of the frame,
  `Z(α, β)² ∏_{k ∈ S} (α² − β²|k|²) = Z(1, 0)²`.
- **`integral_modeE`**, **`integral_modeH`**: **Kraichnan's spectra**, mode by mode:
  `⟨|û_k|²⟩ = α/(α² − β²|k|²)` and `⟨Re(û_k · conj ω̂_k)⟩ = −β|k|²/(α² − β²|k|²)`.
  The means are taken against `e^{−αE−βH}`, stated as `∫ F e^{…} dμ = c ∫ e^{…} dμ`. The
  ratio is `−β|k|²/α`: the helicity spectrum is `|k|²` times the energy spectrum, with the sign
  of `−β`. `integral_sum_modeE` gives the same for any set of modes.
- At `β = 0` this is Lee's equipartition (1952): `⟨|û_k|²⟩ = 1/α` for every `k`.

### 19.4 The lattice ball: shells, `r₃(n)`, class numbers

- `prod_ball_eq`: a product over `S_N` of a function of `|k|²` is `∏_{n=1}^N f(n)^{r₃(n)}`.
- **`Z_ball`**: for `α > |β|√N`,
  `Z(α, β)² ∏_{n=1}^N (α² − β²n)^{r₃(n)} = Z(1, 0)²`. Each shell `|k|² = n` enters with
  multiplicity `r₃(n)`, the `n`-th coefficient of `θ³` (`LatticeShells.hasSum_r3`).
- **`Z_ball_hurwitz`**: for `N < 32` the exponents are Gauss's class-number counts
  `12(H(4n) − 2H(n))` (`LatticeShells.r3_eq_hurwitz`, TauCeti's `hurwitzClassNumber`).
- **`integral_shell_modeE`**: the energy of the shell `|k|² = n ≤ N` has Gibbs mean
  `r₃(n) α/(α² − β²n)`.

**Reading.** At `β = 0` the shell spectrum is `r₃(n)/α`, so its generating function is
`(θ³ − 1)/α` truncated at `q^N`. For `β ≠ 0` the expansion
`α/(α² − β²n) = ∑_j β^{2j}nʲ/α^{2j+1}` makes it `∑_j (β^{2j}/α^{2j+1}) Dʲ(θ³ − 1)`, with
`D = q d/dq`. The free energy expands in the same way:
`2 log(Z(α, β)/Z(α, 0)) = ∑_{j ≥ 1} (β²/α²)ʲ/j · ∑_{k ∈ S_N} |k|^{2j}`. Its coefficients are
the moments of the ball, that is, the truncated Epstein sums `∑_{n ≤ N} r₃(n) nʲ` at
`s = −j`. Neither identity is stated in Lean; both are formal consequences of `Z_ball` and
`integral_shell_modeE`.

### 19.5 The microcanonical measures

The measures are defined by disintegration (Rokhlin 1949; Mathlib's `Measure.condKernel` on a
standard Borel space).

- General statements, for a finite measure `ν` and a measurable `f`:
  - `graphLaw ν f` is the law of `(f, id)`, and `levelMeasure ν f` is its conditional kernel.
  - **`levelMeasure_ne_ae`**: for `ν.map f`-almost every `a`, `levelMeasure ν f a` is carried by
    `{f = a}`.
  - **`map_levelMeasure_ae`**: if `φ` preserves `ν` and `f ∘ φ = f`, then `φ` preserves almost
    every conditional measure. The proof uses the uniqueness of disintegration
    (`eq_condKernel_of_measure_eq_compProd`).
  - **`levelMeasure_withDensity_ae`**: a density that is a function of `f` does not change the
    conditional measures.
- Kraichnan's case:
  - `microE α` is the conditional of `e^{−αE} dμ` on `{E = e}`, and `microEH α β` the
    conditional of `e^{−αE−βH} dμ` on `{E = e, H = h}`.
  - **`microE_ae`, `microEH_ae`**: for almost every level, the measure is carried by the level
    set and preserved by every `φ_t`.
  - **`microE_eq_ae`, `microEH_eq_ae`**: the measures do not depend on `(α, β)`. This is the
    usual passage from the canonical to the microcanonical ensemble (Gibbs 1902;
    Khinchin 1949).
  - `measure_E_le_lt_top`: `μ{E ≤ e} ≤ e^e Z(1, 0) < ∞`.

### 19.6 Not formalised; next

**Not formalised.**
- Gauss's theorem `r₃(n) = 12(H(4n) − 2H(n))` for every `n`. In Lean it holds for `n < 32` by
  `LatticeShells.r3_eq_hurwitz`. Zagier's form of it is `θ³ = 12(𝓗|U₄ − 2𝓗)`, with `𝓗` the
  weight-`3/2` Eisenstein series of class numbers. STRUCTURES 1.171 records the corpus routes.
- The microcanonical measure as the surface measure `dσ/|∇E|` on the ellipsoid `{E = e}` (the
  coarea formula). Ours is defined by disintegration, so its statements hold for almost every
  level.
- Invariance for all `t` at once. It is proved for each `t`, and for countably many `t` at once
  it follows by `ae_all_iff`.
- The limit `N → ∞`, which is Kraichnan's continuum spectra with `α, β` scaled.

**Next.** The owner chose all three, in this order (8 Dec 2026):
- Weak–strong uniqueness in Fourier variables (§18.4). Done in round 16 (§20).
- The free-energy expansion of §19.4 as a Lean statement, tied to `LatticeEpstein`: at `β = 0`
  the Gibbs field is the flat spectrum `|û_k|² = 1/α` used there for the heat moments. Done in
  round 17 (§21).
- Gauss's theorem for every `n` by a corpus route (STRUCTURES 1.171).

## 20. Round 16: weak–strong uniqueness (8 Dec 2026)

The owner chose the three proposals of §19.6 in order; this round is the first. Files
`S73/WeakStrongTools.lean` and `S73/WeakStrong.lean`, commit `2b73ee0`, STRUCTURES 1.192.

### 20.1 The statement

`weak_strong`: let `ν ≥ 0`, let `U` be a Leray–Hopf solution (§18.2) from `u₀` whose energy
bound is the data's energy `E₀ = ∑_k |û₀_k|²`, and let `v` be strong on `[0, T]` with the same
data (`IsStrong ν T M u₀ v`). Then `Û_k(t) = v̂_k(t)` for every `k` and every `t ∈ [0, T]`.

`IsStrong` asks, on `[0, T]`: reality, divergence-free, mean zero, continuity of each mode,
integrability of the nonlinearity `B_k(v)`, the same weak form as §18.2, and the Wiener bound
`∑_k |k|·‖v̂_k(t)‖ ≤ M`. The last makes `∇v` absolutely summable, so `‖∇v‖_∞ ≤ M`; it is the
`L^∞(0, T; L^∞)` end of the Prodi–Serrin scale, in its Fourier form.

### 20.2 The proof, in five steps

1. *Product rule.* Each mode of `U` and of `v` is `û₀_k + ∫(…)`, so the real pairing
   `Re(Û_k · v̄̂_k)` is a primitive too (`pair_of_integral`, from Mathlib's absolutely continuous
   FTC through `mul_of_integral`). Hence `|Û_k − v̂_k|²` has an integral form (`nsq_sub_eq`).
2. *Finite energy sums.* Summing over finite `K` and using the energy inequality of `U` (which
   is the only information about `U` beyond its weak form) gives `sum_nsq_sub_le`.
3. *Limit in `K`.* Letting `K` grow, the cross terms converge by dominated convergence, with
   the trilinear bounds of `WeakStrongTools` as the dominating function; the initial terms
   cancel because `E₀` is exactly the data's energy. This is `relative_energy`:
   `∑_K|ŵ_k(t)|² + 2ν∫₀ᵗ∑_K|k|²|ŵ_k|² ≤ 2∫₀ᵗ rel`.
4. *Cancellation.* With `b(x, y, z) = ∑_{k,p} i(x̂_p · (k − p))(ŷ_{k−p} · z̄̂_k)`,
   antisymmetry in the last two slots (`tri_swap`, by the involution `(k, p) ↦ (p − k, p)`)
   gives `b(u,u,v) + b(v,v,u) − b(v,v,v) = −b(w,v,w)` (`tri_decomp`). The Wiener bound on `v`
   then gives `rel ≤ 3M‖w‖²` (`rel_le`).
5. *Grönwall.* `‖w(t)‖² ≤ 6M∫₀ᵗ‖w‖²` with `w(0) = 0`, so `w = 0` (`eq_zero_of_le_integral`,
   from TauCeti's `le_mul_exp_of_le_add_mul_integral` with `c = 0`).

### 20.3 The witness: the decaying shear

`shear a` puts `(a, 0, 0)` at `e₂` and `(ā, 0, 0)` at `−e₂`; `shearFlow ν a` multiplies mode
`k` by `e^{−ν|k|²t}`. For every `k, p`, either `û_p · (k − p) = 0` or `û_{k−p} = 0`, so there
are no triads and `B_k = 0`: the shear solves the heat equation and Navier–Stokes at once.
`shear_isStrong` proves `IsStrong ν T (shearM a) (shear a) (shearFlow ν a)` for every `T`,
where `shearM a` is the Wiener norm of the data at `±e₂`. Then:
- `lerayHopf_shear`: every Leray–Hopf solution from shear data equals the decaying shear for
  all `t ≥ 0`;
- `galerkin_shear`: a subsequence of the Galerkin approximants (§16–§18) converges, mode by mode
  and at every `t ≥ 0`, to the decaying shear.

The second line is the whole chain at work: Galerkin existence (§17), the Leray–Hopf limit
(§18.2), and weak–strong uniqueness identify a limit that the compactness argument alone does
not determine.

### 20.4 Corpus search and links

- Searched (8 Dec 2026): octo over Mathlib, TauCeti and the local library for weak–strong,
  relative energy, Grönwall and product rules; TauCeti grep for `Gronwall`; corpus `git grep`
  at `origin/main` of formal-workshop and morley-smith-formal for `weak_strong`, `IsStrong`,
  `relative energy`. Found: TauCeti's integral Grönwall (`Analysis/ODE/Gronwall/Integrable`),
  Mathlib's AC FTC. No prior weak–strong statement in the corpus.
- Our links: `tri_self` is the `ℤ³` form of `GalerkinEnergy.pair_nonlin_eq_zero`; the triad
  bounds extend `norm_trm_le` and `sum_mul_norm_le` from §16.

### 20.5 Not formalised; next

**Not formalised.**
- Serrin's class `v ∈ L^r(0, T; L^s)` with `2/r + 3/s = 1`. Ours is the Wiener class with a
  constant bound, which implies `∇v ∈ L^∞`.
- A time-dependent bound `M(t) ∈ L¹(0, T)`; the same proof takes it with Grönwall's variable
  coefficient.
- Existence of strong solutions for small data or short time (Kato, Fujita–Kato). With it,
  `weak_strong` would say that every Leray–Hopf solution is regular for a short time.

**Next.** The free-energy expansion in Lean (§19.4, §19.6), then Gauss for every `n`. The
free energy is done in round 17 (§21).

## 21. Round 17: the free energy as lattice-point moments (8 Dec 2026)

The second of the owner's three. File `S73/FreeEnergy.lean`, commit `2a119eb`, STRUCTURES 1.193.
No named inputs.

### 21.1 The expansion

`Z_sq_mul_prod` (§19.3) makes the free energy a sum of logarithms over modes
(`two_mul_log_Z_ratio`). Expanding each `−log(1 − x)` with Mathlib's
`Real.hasSum_pow_div_log_of_abs_lt_one`, and summing the finitely many series, gives
`hasSum_freeEnergy`:

  `2 log(Z(α, β)/Z(α, 0)) = ∑_{j ≥ 1} (β²/α²)ʲ/j · M_j(S)`,   `M_j(S) = ∑_{k ∈ S}|k|^{2j}`.

On `S_N`, `M_j = ∑_{n=1}^N r₃(n)nʲ` (`mom_ball`), so `hasSum_freeEnergy_ball` is §19.4's reading
made a theorem.

### 21.2 Cumulants of the helicity

`gibbsP μ α = Z(α, 0)⁻¹ • μ.withDensity(e^{−αE})` is a probability measure
(`isProbabilityMeasure_gibbsP`). Its helicity has moment generating function
`Z(α, −t)/Z(α, 0)` (`mgf_hel`), so Mathlib's `cgf` of `H` is half the free energy
(`hasSum_cgf_hel`). Reindexing `j ↦ 2(j + 1)` puts this in the form `∑_m c_m t^m`
(`hasSum_cumCoeff`). The radius `α/(1 + ∑|k|)` bounds `‖c_m‖rᵐ` (`hasFPowerSeriesAt_cgf_hel`), and
uniqueness of power series against Mathlib's `AnalyticAt.hasFPowerSeriesAt` (Taylor coefficients
`iteratedDeriv m f 0/m!`) reads off the cumulants:

- `cumulant_hel_odd`: `κ_{2j+1}(H) = 0`;
- `cumulant_hel_even`: `κ_{2j}(H) = (2j − 1)! α^{−2j} M_j(S)`;
- `integral_hel_sq`: `E[H²] = M₁(S)/α²`, through `iteratedDeriv_two_cgf_eq_integral`, with `0` in
  the interior of the exponential-integrability set by `integrable_gR`;
- on `S_N` (`cumulant_hel_ball`, `integral_hel_sq_ball`): `κ_{2j}(H) = (2j − 1)! α^{−2j}
  ∑_{n ≤ N} r₃(n)nʲ` and `E[H²] = α^{−2}∑_{n ≤ N} n r₃(n)`.

### 21.3 The tie to `LatticeEpstein`

- `integral_weighted_modeE`: the Gibbs mean of `∑ w_k|û_k|²` is `∑ w_k α/(α² − β²|k|²)`.
- `integral_sob`, `hasSum_freeEnergy_sob`: at `β = 0` the spectrum is flat (`1/α`), the Sobolev
  moments of S73(a) have mean `M_j/α`, and the free energy is
  `∑_j (β²/α²)ʲ/j · α⟨‖u‖²_{Ḣʲ}⟩_{α,0}`.
- `integral_stokesMom`: the Stokes flow `û_k(τ) = e^{−ν|k|²τ}û_k` from the `β = 0` field has mean
  `σ`-moment `α⁻¹∑_{k ∈ S}|k|^{2σ}e^{−2ν|k|²τ}`, the flat-spectrum heat moment of §10 truncated to
  `S`.
- `tendsto_heatBall`: on `S_N` this converges to `LatticeEpstein.heatMoment ν σ τ` as `N → ∞`.
  Its Mellin transform is `Γ(w)(2ν)^{−w}Z(w − σ)` (`mellin_heatMoment`).
- `mom_ball_eq_term`, `Z3_neg_nat`: `M_j(S_N)` is a partial sum of `∑ r₃(n)n^{−s}` at `s = −j`.
  `Z3(−j) = 0` for `j ≥ 1` because `1/Γ` vanishes at `−j` and `1 − j` (Epstein's trivial
  zeros). With `Z3(0) = −1`, the ζ-regularised moments of `ℤ³ ∖ 0` are `−1, 0, 0, …`.

### 21.4 The shell spectrum

`hasSum_shell_mean`, `hasSum_shell_spectrum`: the mean energy of the shell `|k|² = n` is
`∑_j β^{2j}/α^{2j+1} · nʲr₃(n)`, the `n`-th coefficient of `∑_j β^{2j}/α^{2j+1}Dʲ(θ³ − 1)`.
The operator `Dʲ` is stated through its coefficients `nʲr₃(n)`, not as `(q d/dq)ʲ` on the
q-series.

### 21.5 Not formalised; next

**Not formalised.**
- `Dʲθ³` as a q-series (the derivative on `LatticeHeat`'s theta function), and its quasimodular
  completion.
- The Weyl asymptotics `M_j(S_N) ~ (4π/(2j + 3))N^{j+3/2}` (a Tauberian step from the pole of `Z`
  at `3/2`).
- The infinite-volume limit of the cumulants with `α, β` scaled.

**Next.** Gauss's theorem for every `n` (STRUCTURES 1.171).

## 22. Round 18: Gauss's formula on square classes (8 Dec 2026)

The third of the owner's three, first part. File `S73/GaussSquareClass.lean`, commit `d52576d`,
STRUCTURES 1.197. One named input, Gauss on squarefree `n`, with a witness for every `n < 32`.

### 22.1 Cohen's factor

`c = (μχ) ⋆ σ₁` (`Hub.cohenAF`) is multiplicative, and its Bell series
`(1 − χ(p)X)/((1 − X)(1 − pX))` gives the three-term law `c(p^{a+2}) = (p + 1)c(p^{a+1}) − p c(pᵃ)`.
Peeling `pᵛ` off `m` turns this into `c(p²m) = (p + 1)c(pm) − p c(m)` for every `m ≠ 0`
(`cohenAF_sq_mul`). When `p ∤ f`, `c(pf) = (p + 1 − χ(p))c(f)` (`cohenAF_prime_mul`).

### 22.2 Hurwitz's recursion for `H`

Every `N > 0` with `−N ≡ 0, 1 (mod 4)` is `n₀f²` with `−n₀` fundamental (`exists_fund_decomp`).
Cohen's formula `H(n₀f²) = H(n₀)c(f)` (`Hub.hurwitz_eq_hurwitz_mul_cohenAF`) then turns 22.1 into
`hurwitz_rec_odd`:

  `H(p²N) = (p + 1 − (−N/p))H(N) − p H(N/p²)`   (`p` odd, every `N`).

If `p ∣ f`, the symbol vanishes and the three-term law applies. If `p ∤ f`, then `p² ∤ N`, since
`−n₀` is fundamental, and `(−N/p) = (−n₀/p) = χ(p)`. `N = 0` and `N ≡ 1, 2 (mod 4)` are checked
directly. The recursion is the one `r₃` obeys (`PallCount.hurwitzRecAt_prime`, §12).

### 22.3 The law at `2` and Gauss's classes

`H(16n) − 3H(4n) + 2H(n) = 0` (`hurwitz_sixteen`). For `n ≡ 0, 3 (mod 4)` this is the three-term
law at `p = 2`. For `n ≡ 1, 2 (mod 4)`, `H(n) = 0`, the conductor of `−4n` is odd and `χ(2) = 0`.
So `G(n) = 12(H(4n) − 2H(n))` satisfies `G(4n) = G(n)` and the odd recursion (`gaussRHS_four_mul`,
`gaussRHS_rec_odd`).

For `N ≡ 3 (mod 4)` the conductor is odd, `f² ≡ 1 (mod 8)`, and `χ(2) = χ₈(−N)`. Hence
`H(4N) = 2H(N)` for `N ≡ 7` and `H(4N) = 4H(N)` for `N ≡ 3 (mod 8)`. With Legendre's
`r3_eight_mul_add_seven`, Gauss holds for every `n ≡ 7 (mod 8)` (`gauss_of_mod_eight_seven`).

### 22.4 The reduction

`gauss_of_squarefree`: strong induction, stripping `4` or an odd `p²` until `n` is squarefree.
`gauss_of_squarefree_classical` states the input in Gauss's shape, on squarefree `n`:

- `r₃(n) = 12H(4n) = 12h(−4n)·(2/w)` for `n ≡ 1, 2 (mod 4)`;
- `r₃(n) = 24H(n)` for `n ≡ 3 (mod 8)`.

The class `n ≡ 7 (mod 8)` is no longer an input.

### 22.5 Construction sheet: Gauss at fundamental discriminants

Listing (8 Dec 2026): `grep` of TauCeti (pin in `lake-manifest.json`) for `Kronecker.Hurwitz`,
`kroneckerHurwitz`, `classNumberRelation`, `class number relation`, `optimal embedding`,
`OptimalEmbedding`, `Venkov` found no matches. `ternary` matched only unrelated files.
`git grep` of origin/main found Kronecker–Hurwitz only in docs and numerics (`CENTRAL-OBJECT.md`
G10–G11 "Next", `S65-TOWER-NOTE.md` §3, `scripts/numerics/frobenius_pencil_volcano.py` V5).
Jacobi's four squares is in Lean as `S56/Ladder32Eta.phi_pow_four`.

**Route B (recommended): Venkov's quaternions.**
- Objects:
  - the Hurwitz order `𝒪` (§12 `QuaternionNeighbours`, `PallCount`);
  - the order `O_D` of discriminant `D = −4n` (`n ≡ 1, 2 mod 4`) or `D = −n` (`n ≡ 3 mod 8`);
  - optimal embeddings `Emb(O_D, 𝒪)`;
  - `Pic(O_D)`, tied to TauCeti's `H` through reduced forms.
- Interactions:
  - B1. `r₃(n) = #Emb(O_D, 𝒪)` on the squarefree classes. Pure Hurwitz quaternions are Lipschitz.
    For `n ≡ 3 (mod 8)` every coordinate is odd, so `(1 + x)/2 ∈ 𝒪`.
  - B2. Left ideals of `𝒪` are principal (Hurwitz's division with remainder).
  - B3. `Pic(O_D)` acts on `Emb/𝒪^×`: if `𝒪φ(𝔞) = 𝒪α`, then `φ ↦ α⁻¹φα`.
  - B4. The action is free.
  - B5. There are `1 − (D/2)` orbits. The connecting module of two embeddings is locally principal
    at odd `p`, where `𝒪_p ≅ M₂(ℤ_p)`. At `2` it carries an orientation in `𝒪/(1 + i)𝒪 ≅ 𝔽₄`.
  - Then `#Emb = (|𝒪^×|/|O_D^×|)·h(D)·(1 − (D/2)) = (24/w)h(D)(1 − (D/2))`, which is
    `gauss_of_squarefree_classical`'s input.
- Missing: B2–B5 in Lean; `|Pic(O_D)|` as TauCeti's class number.
- Read:
  - Venkov (1929);
  - Eichler, *Zur Zahlentheorie der Quaternionen-Algebren* (1955);
  - Voight, *Quaternion Algebras*, ch. 11 (the Hurwitz order) and ch. 30 (optimal embeddings).

**How much of B lane D's `GrossZagier/Embeddings.lean` covers** (commit `624eb3c`, STRUCTURES
1.198, read 8 Dec 2026).
- What it proves. `ncard_embSet_eq` counts the roots of `X² − DX + (D² − D)/4` in an order of
  `ℍ[ℚ, c₁, 0, c₃]` whose basis contains `1`. These roots are the embeddings of
  `O_D = ℤ[(D + √D)/2]`. The count is by Gross's ternary form `2Q − tr²` on the order modulo `ℤ`.
- The Hurwitz order. Take `c₁ = c₃ = −1` and the basis `1, i, j, ζ = (1 + i + j + k)/2`. Then
  `tr = 2x₀ + x₃`, and `Q = 2·nrd = 2(x₀² + x₁² + x₂²) + 2x₃(x₀ + x₁ + x₂) + 2x₃²` is even.
  The form is `2Q − tr² = (2x₁ + x₃)² + (2x₂ + x₃)² + x₃²`, with matrix
  `S = !![4, 0, 2; 0, 4, 2; 2, 2, 3]`.
- From the form to `r₃`. `(x₁, x₂, x₃) ↦ (2x₁ + x₃, 2x₂ + x₃, x₃)` is a bijection onto the
  vectors of `ℤ³` whose coordinates share one parity.
  - For `|D| = 4n` they are all even, since three odd squares sum to `3 (mod 8)`.
  - For `|D| = n ≡ 3 (mod 8)` they are all odd, and every representation of such `n` is all odd.
  - So in both of Gauss's squarefree classes, `#embSet = r₃(n)`.
- Optimality. When `D` is fundamental, `O_D` is maximal, so every embedding is optimal.
- Coverage. This is **all of B1**, given three short pieces:
  - the Hurwitz basis identities, by `ext; simp; ring` as in `Orders37`;
  - the parity bijection;
  - the parity count.
- Not covered: B2–B5, the `Pic(O_D)` action, freeness and the orbit count at `2`. The same action is
  S79 H2's missing piece (Pic on Heegner forms) and lane D's open `h(D)` identification. If B is
  chosen, main will coordinate one generic construction.

**Route A: θ-invertibility and class number relations.**
- A1. `coeff n (phi³) = r₃(n)` (bridge from `LatticeShells` to the q-series).
- A2. `θ` is a unit in `ℤ⟦q⟧`, so Gauss for every `n` ⟺ `∑_t G(n − t²) = r₄(n) = 8σ(n) − 32σ(n/4)`.
- A3. Split by the parity of `t`, this is a set of class number relations at level `4`. One of them
  is Kronecker–Hurwitz `∑_s H(4n − s²) = 2σ(n) − λ(n)`, the central object's standing target.
  Another, `∑_s H(n − s²) = σ(n)/3 − λ(n)/2` for odd `n`, was checked numerically this round.
- Missing: A1; A3. Classically A3 is proved by counting `SL₂(ℤ)`-classes of matrices of
  determinant `n` by trace (Hurwitz), or by the trace formula for weight `2` on `Γ₀(4)`.
- Read: Hurwitz (1885); Zagier (1975); Cohen (1975).

**Route C: Gauss's ternary correspondence.** `x ↦ x^⊥ ∩ ℤ³`. Needs three pieces:
- Hermite's uniqueness of `ℤ³` among positive unimodular ternary lattices;
- the gluing count;
- genus theory (Gauss's duplication), to sum over genera.

**Route D: weight `3/2`.** Zagier's `𝓗` is mock modular. `ShimuraKohnen/CohenEisenstein` covers
even `k ≥ 4`; `k = 2` needs the non-holomorphic completion or Siegel's theorem for the one-class
genus of `x² + y² + z²`.

### 22.6 The bridge `coeff n (φ³) = r₃(n)` (route-neutral prep)

File `S73/ThetaCube.lean`, STRUCTURES 1.199. No named inputs.
- `phi_pow_three_ser`: S54's `ser_mul`, applied twice, makes `φ³` the lattice series of
  `a² + b² + c²` on `(ℤ × ℤ) × ℤ`.
- `coeff_phi_pow_three`: its fibres are S73's shells under `k ↦ ((k₀, k₁), k₂)`, so
  `coeff n (φ³) = r₃(n)`. In series form, `phi_pow_three`: `φ³ = ∑ r₃(n)Xⁿ`.
- `phi_mul_r3`: with S56's `phi_pow_four`, `φ·∑ r₃(n)Xⁿ = 1 + 8S(X) − 32S(X⁴)`.

This is A1 of route A, and the step before A2. B can use it to read Eichler's count as a q-series.

**Next.** The owner's choice of route for the core (main is relaying it). Until then, only
route-neutral prep.

## 23. Route B: Gauss at fundamental discriminants by optimal embeddings (from 8 Dec 2026)

The owner chose route B (quaternions as the working medium; his words are in
`docs/private/OWNER-WORDS.md`). Main asked for B1 at once and for the `Pic(O_D)` action as one
generic construction, imported read-only by lane D (Gross's `h(D) = e₁/2 + e₂` at 37) and by
S79 H2 (the Pic action on Heegner forms). S73 is its single writer.

### 23.1 B1 (done, commit `349f707`)

`S73/HurwitzEmbeddings.lean` applies lane D's `ncard_embSet_eq` to the Hurwitz basis
`1, i, j, ζ`. The results are `ncard_embSet_four_mul` (`#embSet(−4n) = r₃(n)`) and
`ncard_embSet_of_mod_eight` (`#embSet(−n) = r₃(n)` for `n ≡ 3 (mod 8)`).

### 23.2 Construction sheet for B0, B2–B8

Listing (8 Dec 2026). TauCeti pin `0ebf08e`:
- `BinaryQuadraticForm/PicAction.lean`: `Pic(O)` acts simply transitively on CM homothety
  classes via `ι(𝔞) ⊂ ℂ` (`complexFractionalIdeal`, `instIsPretransitivePicCMHomothetyClass`,
  `stabilizer_pic_eq_bot`).
- `ComplexMultiplication.lean`: `cmHomothetyClassEquivPic`, `posDefProperClassEquivPic`.
- `GlobalNumberFields.Pic O = ClassGroup O.toSubalgebra`, with
  `O = QuadraticOrder.numberFieldOrder D hD` in `K = QuadraticAlgebra ℚ D 0`.

Hub has `card_pic_intAddMulOrder_eq_card_primitiveReducedForms` (via `HurwitzTower`).

Not found:
- the existence half of Legendre's three-square theorem: Mathlib `NumberTheory/` has only
  `SumFourSquares` and `SumTwoSquares`; TauCeti has no `three_squares`/`ThreeSquare`; the corpus
  has only the easy half (`ShimuraRay`, `r3_eight_mul_add_seven`);
- any quaternionic `Pic` action.

Mathlib does have Dirichlet's theorem (`LSeries/PrimesInAP`, `Nat.forall_exists_prime_gt_and_eq_mod`).

**Objects.**
- `B = ℍ[ℚ, c₁, 0, c₃]` (lane D's convention).
- An order `𝒪` with **class number one**: every left `𝒪`-ideal with bounded denominators is
  `𝒪α`.
- `K = QuadraticAlgebra ℚ D 0` and `O = numberFieldOrder D hD` (TauCeti).
- Optimal embeddings `φ : K →ₐ[ℚ] B` with `φ⁻¹(𝒪) = O`.
- For a fractional ideal `𝔞`, the ℤ-submodule `φ(𝔞) ⊂ B`; this mirrors TauCeti's
  `complexFractionalIdeal`.

**Steps.**
- **B2 (Hurwitz).** Class number one by Hurwitz's division with remainder: every `x ∈ B` has
  `q ∈ 𝒪` with `nrd(x − q) < 1`. A left ideal is generated by any nonzero element of least norm;
  bounded denominators make the norms discrete.
- **B3 (generic).** The action. For `𝔞` invertible, `𝒪φ(𝔞) = 𝒪α` and `[𝔞]·φ = αφα⁻¹`.
  - *Lemma L:* `𝒪φ(𝔟) ∩ φ(K) = φ(𝔟)` for `φ` optimal and `𝔟` invertible. If
    `x ∈ 𝒪φ(𝔟) ∩ φ(K)`, then `xφ(𝔟⁻¹) ⊆ 𝒪 ∩ φ(K) = φ(O)`, so `x ∈ φ(𝔟)`.
  - Optimality of `[𝔞]φ` follows from L, and well-definedness on `Emb/𝒪^×` and on classes from
    `𝒪φ(λ𝔞) = 𝒪αφ(λ)`.
  - Composition: `[𝔞]([𝔟]φ) = [𝔞𝔟]φ`, since `𝒪βφ(𝔞) = 𝒪φ(𝔟𝔞)`.
  - `nrd(α) = N(𝔞)`, from `𝒪φ(𝔞)φ(𝔞̄)𝒪 = N(𝔞)𝒪 = 𝒪αᾱ𝒪`.
- **B4 (generic).** Freeness. If `[𝔞]φ = uφu⁻¹`, then `u⁻¹α` centralises `φ(K)`, so it is
  `φ(λ)`. Then L gives `𝔞 = λO`. The centraliser of `φ(K)` in `B` is `φ(K)`, by coordinates.
- **B5 (generic reduction plus a Hurwitz lemma).** Transitivity up to orientation, for `O`
  maximal.
  1. Skolem–Noether by hand: for `x = φ(√D)` and `y = ψ(√D)`, the element `ρ = n − yx`
     satisfies `ρx = yρ`. If `ρ = 0`, then `y = −x` and a pure quaternion orthogonal to `x`
     works.
  2. With `ε ∈ 𝒪` intertwining and `𝔞 = φ⁻¹(𝒪ε)`, set `J = 𝒪εφ(𝔞⁻¹)`. Then `J ⊇ 𝒪` and
     `J ∩ φ(K) = φ(O)`.
  3. Write `J = 𝒪δ⁻¹` with `δ ∈ 𝒪`. Then `ε' = δ̄` intertwines `φ` with an optimal `χ`, and
     `𝒪ε' ∩ φ(K) = m·φ(O)` with `m = nrd(δ)`. So `φ(O) ↠ 𝒪/𝒪ε'`, a cyclic `O`-module of order
     `m²`.
  4. Hence the left action is a ring map from `𝒪` onto the commutative ring `O/mO`.
  5. *Char-2 lemma (Hurwitz, or any order containing `i, j` with `c₁c₃ ∈ ℤ`):* a ring map from
     `𝒪` to a commutative ring kills `2c₁c₃`, since `2f(ij) = 0` and `f(ij)² = −c₁c₃`. For
     Hurwitz this gives `m ∣ 2`.
  6. If `m = 2`, then `O/2O` is a quotient of `𝒪/π𝒪 ≅ 𝔽₄` (the commutator ideal is `π𝒪`,
     `π = 1 + i`), so `2` is inert. Hence one orbit if `(D/2) = 0` and two if `(D/2) = −1`.
  7. The orbits are told apart by the orientation `O/2O ≅ 𝔽₄ → 𝒪/π𝒪`. It is preserved by
     `𝒪^×` and by `[𝔞]` with `𝔞` prime to `2`, and swapped by `π`-conjugation:
     `πζπ⁻¹ − ζ = −j ∉ π𝒪`, checked by hand.
- **B0 (Hurwitz).** Existence of one embedding, which is Legendre's three-square theorem for
  squarefree `n ≢ 7 (mod 8)`. Route: Ankeny (1957), Dirichlet's theorem plus Minkowski's convex
  body theorem, both in Mathlib. Alternative: Davenport–Cassels plus a rational representation.
- **B6.** Orbit–stabiliser: the stabiliser of `φ` in `𝒪^×` is `φ(O^×)` (B4's centraliser), and
  `|𝒪^×| = 24`. So `#Emb = (24/w)·#(Emb/𝒪^×)`.
- **B7.** `|Pic(O)| = h(D)`, by TauCeti's `posDefProperClassEquivPic` and Hub's
  reduced-form count; `H(|D|) = 2h(D)/w` for fundamental `D`.
- **B8.** Assembly: `r₃(n) = (24/w)·h·(1 − (D/2)) = 12(1 − (D/2))H(|D|)`. This is
  `gauss_of_squarefree_classical`'s input, so Gauss holds for every `n` with no named input.

**Files.**
- `S73/OptimalEmbeddingsPic.lean`: B3, B4 and the generic part of B5. Imported read-only by lane D
  and S79 H2.
- `S73/HurwitzClassOne.lean`: B2, the char-2 lemma, the orientation.
- `S73/LegendreThree.lean`: B0.
- `S73/GaussCore.lean`: B6–B8.

**Read.**
- Voight, *Quaternion Algebras*, §11 (the Hurwitz order) and ch. 30 (optimal embeddings).
- Eichler (1955).
- Venkov (1929).
- Ankeny, *Sums of three squares*, Proc. AMS 8 (1957).

**Classical status.** Every step is classical: Eichler's embedding theorem, Hurwitz's
arithmetic, Legendre–Gauss. The elementary handling of B5 through the char-2 lemma replaces the
usual local analysis. It is a proof route, not a new result.

### 23.3 B2–B5 (done, 8 Dec 2026)

All of the following is proved in Lean with standard axioms, with no named inputs left in the
`O_D` statements.

- **B3–B4, generic** (`S73/OptimalEmbeddingsPic.lean`, commits `b4905a7`, `115cbcf`). This file
  is imported read-only by lane D and by S79 H2.
  - Lemma L: `mem_om_mul_imU`.
  - The action: `Acts`, `isOptimal_conj`, `Acts.unique`, `Acts.mul`, `Acts.spanUnit_mul`, and
    `picMulAction` on `EmbClass`.
  - Freeness: `smul_mk_eq_self_iff`, given the centraliser.
  - The generic half of B5: `exists_reduce`, which turns an intertwiner `ε ∈ 𝒪` into `γ` with
    `γ⁻¹ ∈ 𝒪` and `𝒪γ ∩ φ(K) = φ(R)`.
- **B2, generic** (`S73/QuaternionOrders.lean`, `083a469`).
  - `classNumberOne_of_euclid`.
  - `centraliser_of_sq`: the centraliser of `t` with `t² = d < 0` is `ℚ + ℚt`.
  - `exists_intertwiner`: Skolem–Noether by hand, `ρ = −d − yx`.
- **B2, Hurwitz** (`S73/HurwitzClassOne.lean`, `6a8bf98`). `euclid` by rounding coordinates, and
  `classNumberOne` (Hurwitz 1896).
- **B5, Hurwitz** (`S73/HurwitzOrbits.lean`, `3b824e2`, `91e7f70`, `044d53e`). This part is
  generic in `R`, given `RankTwo R K` (`[R : mR] = m²`).
  - The index: `relIndex_om_mul_span`, `[𝒪 : 𝒪y] = nrd(y)²`, from the determinant of right
    multiplication.
  - Step 5, the char-2 lemma: `nrd_inv_eq_one_or_two`.
  - The cover: `orbit_cover`, so every class is `[𝔞]φ` or `[𝔞](π⁻¹φπ)`.
  - Step 7, the orientation modulo `π𝒪`: `SameOrient`, `sameOrient_of_acts`, `smul_ne_piConj`.
  - The ramified case: `exists_smul_eq_piConj`, with `𝔭 = φ⁻¹(𝒪π)`.
  - The split case: `isEmpty_emb_of_split`. An element of odd trace and even norm lies outside
    `𝒪`.
  - The counts: `card_orbits_eq_two` and `card_orbits_eq_one`.
- **The inputs witnessed for `O_D`** (`S73/HurwitzOrbitsQuadratic.lean`, `044d53e`, `150f172`).
  - `rankTwo`.
  - `exists_intertwiner_quadratic`.
  - `centraliser_quadratic`, which gives `smul_mk_eq_self_iff_quadratic`.
  - `isDedekindDomain`, from Tau Ceti's `toSubalgebra_eq_integralClosure_iff`.
  - The elements `ω`, `√d` and `1 + √d`.
- **The result.** For `D < 0` fundamental and one optimal embedding:
  - `card_orbits`: there are `1 − χ₈(D)` `Pic(O_D)`-orbits on `𝒪ˣ`-classes;
  - `isEmpty_emb_split`: there are no embeddings when `D ≡ 1 (mod 8)`;
  - `card_orbits_inert`: two orbits when `D ≡ 5 (mod 8)`;
  - `card_orbits_ramified`: one orbit when `D ≡ 0 (mod 4)`.

  This is Eichler's local embedding number at `2` (Eichler 1955; Vignéras 1980, III §5).

The construction sheet's step 3 was replaced by `[𝒪 : L] = m² = [φ(R) : φ(R) ∩ L]` for
`L = m·𝒪γ`. Then `𝒪 = φ(R) + L`, and `ij = −ji` with `(ij)² = −1` gives `2 ∈ L`. In the
ramified case `π𝒪` is reached as `𝒪φ(𝔭) = 𝒪α` with `nrd α = 2`, and `π⁻¹φπ` and `πφπ⁻¹` differ by
`i ∈ 𝒪ˣ`, since `π² = 2i`.

Next: B0 (existence: Legendre, by Ankeny), B6 (the stabiliser and `|𝒪ˣ| = 24`), B7
(`|Pic| = h(D)`), and B8 (assembly).

### 23.4 Main's API requests, and the B0 listing (8 Dec 2026)

**The generic action** (`a5a52a7`). `picMulAction` now needs only
`Fact (PrincipalImages R K 𝒪)`, meaning every `𝒪φ(𝔞)` is `𝒪α`. `ClassNumberOne` supplies this as
an instance, so the Hurwitz files did not change.

The reason is that `ClassNumberOne` asks the condition of every left `𝒪`-ideal, and it fails in
two cases S79 H2 needs:
- a non-maximal order, where a lattice with a larger left order is not `𝒪α`;
- a split algebra, where `M₂(ℤ)e₁₁` is not `𝒪α`.

`𝒪φ(𝔞)` is always locally principal, so `PrincipalImages` holds for Eichler orders in `M₂(ℚ)`
(Eichler, strong approximation). Nothing in `OptimalEmbeddingsPic` assumes definiteness,
a division ring, or maximality.

**Pairs `(I, φ)` for lane D at 37.** This is not built yet; Gauss comes first. The intended form:
- pairs `(I, φ)`, with `I` a lattice of left order exactly `𝒪` and `φ` optimal into `O_r(I)`;
- equivalence `(I, φ) ~ (Iβ, β⁻¹φβ)` for `β ∈ Bˣ`;
- action `[𝔞](I, φ) = (Iφ(𝔞), φ)`.

This action needs no choice of `α` and no class number one. Optimality into `O_r(Iφ(𝔞))` is
Lemma L's computation. Principal ideals act trivially because `φ(x)` commutes with `φ`. Freeness
comes from the centraliser and cancelling `I`.

The class-number-one statements become a corollary: `(𝒪α, φ) ~ (𝒪, αφα⁻¹)`, which is an
equivariant bijection with `EmbClass`. The new names (`Pair`, `PairClass`, `pairMulAction`) slot
in beside `Emb`, `EmbClass` and `picMulAction` without renaming them.

**The char-2 lemma standalone** (`75f41cb`):
- `two_mul_map_mul_self_eq_zero`: if `ij = −ji`, a ring map to a commutative ring kills
  `2(ij)²`;
- `two_eq_zero_of_ringHom`: for the Hurwitz order it kills `2`.

**B0 listing (8 Dec 2026).**
- `morley-smith-formal` at `origin/main` (`b57585f`), `git grep -i` for
  `legendre|three.?squares|threeSquare|sum_three_sq|ankeny|r₃` in `*.lean`: only
  `SilentShells/{Challenge,Solution}.lean` (`sum_three_sq_ne`, the easy half).
- The workshop at `origin/main`, the same grep over `*.lean`, `docs/*.md` and `scripts/`: only
  `Workshop/SilentShells` and documentation.
- Mathlib `NumberTheory/` (`ls`): `SumTwoSquares.lean`, `SumFourSquares.lean`, no three squares.
  `grep -rliE "ankeny|three_squares|threeSquares|sum_three_sq|ThreeSquare"` over Mathlib and
  TauCeti (pin `0ebf08e`, 1 Dec 2026): no hits (only `prime_three.squarefree` false positives).
- Octo (mathlib/core), queries "every natural number not of the form 4^a(8b+7) is a sum of three
  squares", "Davenport-Cassels lemma", "Ankeny sums of three squares": only
  `Nat.sum_four_squares`, `Nat.eq_sq_add_sq_iff`, `Nat.Prime.sq_add_sq`.
- Ingredients present:
  - Mathlib's Minkowski convex body theorem
    (`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`);
  - Dirichlet's theorem (`Nat.forall_exists_prime_gt_and_eq_mod`);
  - two squares (`Nat.eq_sq_add_sq_iff`);
  - **TauCeti's Hasse–Minkowski theorem over number fields**:
    `QuadraticForm.represents_iff_locallyRepresentsScalar` (O'Meara 66:3) in
    `QuadraticForm/Global/Isotropy.lean`, through `LocallyRepresentsScalar` at the adic
    completions and the real places.

**Two routes for B0:**
- **(i) Ankeny (1957).** Choose a prime `q` by Dirichlet, then apply Minkowski in a lattice of
  determinant `n²`. This is elementary and long.
- **(ii) Davenport–Cassels with Hasse–Minkowski.** TauCeti gives a rational representation of `n`
  once `x² + y² + z²` represents `n` locally:
  - at odd `p`: a unimodular ternary form is isotropic;
  - at `2`: `−n` is not a square in `ℚ₂`;
  - at `∞`: `n > 0`.

  Davenport–Cassels is our own, elementary and short: rounding gives `Q(x − y) ≤ 3/4 < 1`, which
  turns a rational point into an integral one. The cost is the local work at the adic completions
  of `𝓞 ℚ`, mainly `ℚ₂`.

Both are classical. (ii) uses TauCeti's statement as given. I recommend (ii) if TauCeti's
completion API makes the `2`-adic step cheap, and (i) otherwise. I will measure that before
committing to either.

**Choice (8 Dec 2026): route (ii).** The measurement:
- TauCeti's `represents_iff_locallyRepresentsScalar` uses only standard axioms (checked with
  `#print axioms`), and its import closure builds.
- `atFinitePlaceWeightedSumSquares` and `atRealPlaceWeightedSumSquares` (`Global/Localization.lean`)
  identify the localisation of `x² + y² + z²` with the diagonal form over the completion.
- Mathlib's `Rat.HeightOneSpectrum.adicCompletion.padicEquiv : v.adicCompletion ℚ ≃A[ℚ] ℚ_[p]`
  carries a representation over `ℚ_[p]` across.
- The `2`-adic step is therefore Hensel's lemma (`hensels_lemma`) for `X² − u` with `u ≡ 1 (mod 8)`.
  No new `2`-adic layer is needed. Route (i) would need Minkowski in a lattice built from a Dirichlet
  prime, and several cases mod 8.

### 23.5 B6–B8 (done, 8 Dec 2026)

**B6, orbit–stabiliser** (`24a28f9`).
- Generic, in `S73/OptimalEmbeddingsCount.lean`: `𝒪ˣ` acts on `Emb(R, 𝒪)` by conjugation, its orbits are
  `EmbClass` (`embClassEquiv`), and `u` fixes `φ` exactly when it commutes with `φ(K)`.
- Group theory: `card_mul_eq_of_card_stabilizer` (`#X · w = #orbits · #G` for constant stabiliser size) and
  `card_eq_of_stabilizer_eq` (`#X = #orbits · [G : P]` for one stabiliser `P`).
- Hurwitz, in `S73/HurwitzCount.lean`: `card_units` (`|𝒪ˣ| = 24`, by coordinates and `decide`), `finite_emb`,
  `card_stabilizer` (`φ(O_Dˣ)`, from `centraliser_quadratic`), **`card_emb_mul_w`**:
  `#Emb(O_D, 𝒪) · w = #(Emb/𝒪ˣ) · 24` with `w = 6, 4, 2`.

**B7, the class number** (`557aa21`).
- Generic: `stabilizer_eq_principal` (the stabiliser of every class is the principal ideals, by freeness) and
  **`card_embClass_eq`**: `#(Emb/𝒪ˣ) = #(Pic-orbits) · #ClassGroup(R)` (Mathlib's `ClassGroup.equiv`).
- Hurwitz, in `S73/HurwitzEichler.lean`:
  - `card_classGroup`: `#Pic(O_D)` is the number of primitive reduced forms (Tau Ceti's `nat_card_pic`);
  - `hurwitzClassNumber_of_fundamental`: for `−n` fundamental only the term `g = 1` of Tau Ceti's
    `H(n) = Σ_{g² ∣ n} 2h(−n/g²)/w(−n/g²)` survives, since `−n/g²` is not a discriminant for `g > 1`
    (`IsFundamentalDiscr.eq_one_of_eq_sq_mul`);
  - **`card_emb_eq`**: given one optimal embedding, `#Emb(O_D, 𝒪) = 12(1 − χ₈(D))H(|D|)`, from B5, B6 and the two
    lines above; `card_emb_eq_of_split` covers `D ≡ 1 (mod 8)`, where both sides vanish.

**B8, the bridge to `r₃`** (`d4ab244`), in `S73/HurwitzGauss.lean`.
- `fg_hurwitz`, `isIntegral_of_mem`: `𝒪` is spanned by `1, i, j, ζ`, so its elements are integral over `ℤ`.
- **`isOptimal_of_fundamental`**: for `D` fundamental, every ring map `ℚ(√D) → ℍ` with `φ(ω) ∈ 𝒪` is optimal:
  `φ⁻¹(𝒪)` is integral, and `O_D` is the integral closure (Tau Ceti's `toSubalgebra_eq_integralClosure_iff`).
- `embOfRoot`: a root `q` of `X² − DX + (D² − D)/4` gives `√D ↦ 2q − D` (`two_root_mul_self`) and `ω ↦ q`.
- **`card_emb_eq_ncard`**: `φ ↦ φ(ω)` in coordinates is a bijection `Emb(O_D, 𝒪) ≃ embSet hurB D`, B1's set.
- `r3_eq_of_four_mul` (`r₃(n) = 12H(4n)`, `n ≡ 1, 2 mod 4`) and `r3_eq_of_mod_eight_three` (`r₃(n) = 24H(n)`,
  `n ≡ 3 mod 8`), for squarefree `n` with `r₃(n) ≠ 0`: `χ₈(−4n) = 0`, `χ₈(−n) = −1`.
- **`gauss_of_legendre`**: `r₃(n) = 12(H(4n) − 2H(n))` for every `n`, given
  `hL : ∀ n, Squarefree n → n % 8 ≠ 7 → r₃(n) ≠ 0`. This discharges `h12` and `h3` of
  `gauss_of_squarefree_classical`.
  - `hL` is Legendre's existence statement (Legendre 1798; Gauss 1801, art. 291). It is true, it is free of the
    count, and it is witnessed below `12` by `legendre_lt_twelve` (`decide +kernel`).

All declarations use standard axioms only.

**What is left for Gauss: B0**, discharging `hL`. The routes are those of §23.4. A nonempty `Emb` is the same as
`r₃(n) ≠ 0` (`card_emb_eq_ncard`), so B0 is exactly the existence half of Legendre's theorem for squarefree `n`.

### 23.6 B0 construction sheet: Legendre's existence by Hasse–Minkowski and Davenport–Cassels

**Goal.** `legendre_squarefree : Squarefree n → n % 8 ≠ 7 → r₃(n) ≠ 0`, which discharges `hL` of
`gauss_of_legendre` and makes Gauss's formula unconditional.

**Objects.**
- `Q = weightedSumSquares ℚ (fun _ : Fin 3 => 1)` on `Fin 3 → ℚ`, over the number field `ℚ`.
- The places of `ℚ`: `v : HeightOneSpectrum (𝓞 ℚ)` with `p = primesEquiv v`, and the one real place.
- `ℤ_[p]`, `ℚ_[p]`, and `padicEquiv v`.

**Steps.**
1. *Hensel.* If `‖a₀² + c‖ < ‖2a₀‖²` in `ℤ_[p]`, then `z² + c = 0` has a root (`hensels_lemma` with
   `F = X² + C c`).
2. *Odd `p`.* `ZMod.sq_add_sq` gives `a² + b² = −1` in `𝔽_p`. One of `a`, `b` is a unit, and Hensel lifts
   it, so `α² + β² = −1` in `ℤ_[p]`. Then
   `((n − 1)/2·α)² + ((n − 1)/2·β)² + ((n + 1)/2)² = n`.
3. *`p = 2`.* For `n ≡ 1, 2, 3, 5, 6 (mod 8)` choose `(b, c) = (0, 0), (1, 0), (1, 1), (2, 0), (1, 2)`, so
   that `u = n − b² − c² ≡ 1 (mod 8)`. Hensel at `a₀ = 1`, with `‖1 − u‖ ≤ 1/8 < 1/4 = ‖2‖²`, gives
   `u = a²`.
4. *Transport.* Send `ℚ_[p]` to `v.adicCompletion ℚ` by `padicEquiv⁻¹`, a `ℚ`-algebra map, so it fixes `n`.
   Then go through `atFinitePlaceWeightedSumSquares`. The real place uses `(√n, 0, 0)`.
5. *Hasse–Minkowski* (TauCeti) gives `x ∈ ℚ³` with `x₁² + x₂² + x₃² = n`.
6. *Davenport–Cassels* (our own). Write `x = z/d`, so `Q(z) = nd²`. Round: `z = dq + r` with `2|rᵢ| ≤ d`,
   so `0 < Q(r) ≤ 3d²/4 < d²` unless `d ∣ z`. Put `e = nd − dQ(q) − 2⟨q, r⟩`; then `de = Q(r)` and
   `0 < e < d`. The second intersection of the line through `q` and `x` with the sphere is
   `z' = eq + (Q(q) − n)r`, with `Q(z') = ne²`. Strong induction on `d`.
7. *Assemble.* The integer point lies in `shell n`, so `r₃(n) ≠ 0`. Then `gauss_of_legendre` gives
   `r₃(n) = 12(H(4n) − 2H(n))` for all `n`.

**What is missing.** Nothing in the libraries is missing. Step 6 and the explicit local points are new
code.

**Classical.** Legendre (1798); Gauss (1801, art. 291); Hasse–Minkowski (Hasse 1923); Davenport–Cassels
(Cassels, *Rational Quadratic Forms*, ch. 6 lemma, attributed to Davenport and Cassels; Aubry 1912 for
three squares) `[memory]`.

### 23.7 B0 (done, 8 Dec 2026)

`e1feede`, `S73/LegendreThreeSquares.lean`, following the sheet of §23.6 step by step.
- **Davenport–Cassels**: `exists_round`, `exists_int_of_scaled` (strong induction on the denominator,
  identities by `linear_combination`), `exists_int_of_rat`.
- **Local points**: `exists_sq_add_eq_zero` (Hensel for `X² + c`), `exists_sq_add_sq_eq_neg_one`,
  `exists_sq_of_mod_eight`, `exists_padic`.
- **Places**: `represents_atFinitePlace_of` and `represents_atRealPlace_of` are stated over a general number
  field `K`. At `K = ℚ` the completion carries two `ℚ`-algebra structures (`DivisionRing.toRatAlgebra` and
  `instAlgebraAdicCompletion`), and `padicEquiv.symm` re-synthesises the wrong one. The proof therefore uses
  only the forward `padicEquiv`, through `EquivLike.surjective` and `injective`.
- **Global**: `locallyRepresents`, `exists_rat` (Tau Ceti's Hasse–Minkowski), `legendre_squarefree`.
- **`gauss`**: `r₃(n) = 12(H(4n) − 2H(n))` for every `n`, with no named inputs and standard axioms only.

Route B is complete: B0–B8 are in Lean. The pairs `(I, φ)` version for lane D waits for lane D to ask
(main, 8 Dec).

## 24. Next (proposals, not agreed; 8 Dec 2026)

The owner's three S73 items are done: weak–strong uniqueness (§20), the free energy (§21) and
Gauss's formula for every `n` (§22–§23). Until he chooses, only small fills go in.

### 24.1 Small fills done meanwhile

`S73/GaussCorollaries.lean` (STRUCTURES 1.219, corollaries), standard axioms:
- `legendre`: `r₃(n) ≠ 0 ↔ n ≠ 4^a(8b + 7)`;
- `eureka`: every `n` is a sum of three triangular numbers (Gauss, 1796);
- `class_number_relation`: `∑_{i+j=n} r₁(i)(H(4j) − 2H(j)) = (2/3)(σ(n) − 4σ(n/4))` for `n ≥ 1`,
  from `θ · θ³ = θ⁴`.

### 24.2 Options

- **A. Fluids (the thread of F1–F4 and rounds 12–17): short-time strong solutions in the Wiener
  class.**
  - Statement: for divergence-free Wiener-class data (`∑|û₀(k)| < ∞`), Duhamel's formula is a
    contraction on `[0, T]`. With round 16's `weak_strong`, every Leray–Hopf solution from such
    data equals the strong one for a short time. This is the Fujita–Kato step named in §20.5.
  - Scale: medium, about 600–1000 lines. It needs no new library layer: round 13's Duhamel
    formula is the model and the Wiener class is a convolution algebra.
  - Smaller alternatives in the same thread:
    - Cheskidov's range `α < 1/3` for the dyadic blow-up (§18.4);
    - the Weyl asymptotics of the shell moments `M_j(S_N)` (§21.5).
- **B. The pairs `(I, φ)`, for lane D (Gross's formula at `37`).**
  - Statement: `Pic(O_D)` acts on pairs (right ideal class `I`, optimal embedding into the left
    order of `I`), giving Eichler's formula summed over ideal classes (Vignéras III §5)
    `[memory]`.
  - Reused: B2–B4 and B7 are already stated for any order in any ring.
  - New: right ideal classes, their left orders, and the orbit count at `p`.
  - Scale: large, about 1500–2500 lines. At `p = 37` the class number is `3`, and the left
    orders must be built explicitly.
  - Lane D has not asked; it is on `L(E^D, 1) ≠ 0` by modular symbols.
- **C. Other class-number-one definite orders: `r_Q(n)` for the trace-zero norm forms at
  `p = 3, 5, 7, 13`.**
  - These are the primes besides `2` whose maximal order in `B_{p,∞}` has class number one.
    Eichler's mass formula `(p − 1)/24` then gives `|𝒪ˣ| = 12, 6, 4, 2` `[memory]`.
  - Statement: Eichler's formula with the orbit count `1 − (D/p)` at `p` gives the analogue of
    Gauss's formula for each form.
  - Existence uses B0's place helpers (Hasse–Minkowski), then the descent where the form's
    covering radius is below `1`, and class number one otherwise.
  - Reused: B2–B4, B6–B8 and B0's generic part.
  - New per prime: the order, its units, class number one, and the orbits at `p`.
  - Scale: medium per prime, about 800–1200 lines at `p = 3`. Class number one by rounding works
    for `p = 3, 5` `[memory]`; `7` and `13` need another argument.
- **D. Class-number relations by trace (Eichler's trace formula for the Hurwitz order).**
  - The Hurwitz quaternions of norm `n` number `24σ_odd(n)`. Grouping them by trace `t` counts
    the embeddings of every order of discriminant `t² − 4n`, so B8's count, extended to
    non-maximal orders, gives a relation `∑_t c_t H(4n − t²) = σ_odd`-type of Kronecker–Hurwitz
    shape. The weights `c_t` at `2` are to be fixed in a sheet. §24.1's relation is its
    Lipschitz shadow.
  - New: optimal embeddings of non-maximal orders (conductors), and the orbit count at `2` for
    them.
  - Scale: medium, about 600–900 lines.

Recommendation: C at `p = 3` if the owner wants route B to grow. It reuses the most of route B
and gives a new classical formula at each step. A if he wants the fluids thread back. B waits for
lane D.
