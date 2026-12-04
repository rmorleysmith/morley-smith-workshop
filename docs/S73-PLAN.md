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
  identity `E' = −2ν ∑ |k|²|û_k|²` for the truncation.
- **(b) Dyadic shell model.** Done in part (§4).
- **(c) Shell sums as Dirichlet/Mellin objects.** First target: for `e_n ≥ 0` supported on `n = λ^j`,
  the moment `M_s = ∑ λ^{2sj} e_j` as a Dirichlet series in `−2s` with abscissa `σ_c`; Lean: blow-up of
  `M_s` at time `t` ⇔ `σ_c(t) ≤ s` (moment blow-up is an abscissa crossing). Then log-periodic profiles
  ↔ poles on `s₀ + 2πiℤ/log λ`.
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
