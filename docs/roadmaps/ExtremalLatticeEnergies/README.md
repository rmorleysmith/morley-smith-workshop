# Roadmap: Extremal lattice energies, Montgomery's hexagonal minimum, and Epstein zeta minima

**Summary.** Among all lattices of fixed covolume in Euclidean space, which configuration minimizes pairwise interaction energy? This roadmap develops the analytic and variational theory of lattice energies for positive definite quadratic forms of unit determinant: the normalized lattice theta function `Θ_Λ(t) = ∑_{v ∈ Λ} e^{−π t ‖v‖²}` for `t > 0`, the Epstein zeta function `E_Λ(s) = ∑_{v ∈ Λ ∖ {0}} ‖v‖^{−2s}` with its meromorphic continuation and functional equation, general completely monotonic interaction potentials `∑_{v ∈ Λ ∖ {0}} f(‖v‖²)`, and in dimension two the modular discriminant height `(Im τ)⁶ |Δ(τ)|` together with the zeta-regularized determinant of the Laplacian on flat unit-area two-tori.

The headline theorems are fourfold. First, **Montgomery's theorem (1988):** for every positive temperature `t > 0`, the hexagonal lattice `Λ_ρ = (Im ρ)^{−1/2}(ℤ ρ + ℤ)` at `ρ = −1/2 + i√3/2` uniquely minimizes `Θ_τ(t)` over all covolume-one planar lattices, with `Θ_ρ(t) ≤ Θ_τ(t)` for every `τ` in the upper half-plane and equality if and only if `τ` lies in the `SL₂(ℤ)`-orbit of `ρ`; along the way, `Θ_{x+iy}(t)` strictly decreases in `x ∈ (0, 1/2)` for every `y ≥ 1/2` and strictly increases in `y > √3/2` along `x = ±1/2`. Second, the **Rankin–Cassels–Ennola–Diananda theorem (1953–1964)** and the **Osgood–Phillips–Sarnak height maximum (1988):** for every real `s > 1`, and via meromorphic continuation for every real `s > 0` with `s ≠ 1`, the hexagonal lattice uniquely minimizes `E_τ(s)` among covolume-one planar lattices; at the simple pole `s = 1`, Kronecker's first limit formula yields that `(Im τ)⁶ |Δ(τ)|` — and equivalently the zeta-regularized determinant `(Im τ) |η(τ)|⁴` of the flat-torus Laplacian — attains its unique global maximum on `SL₂(ℤ) \ ℍ` at the hexagonal orbit. Third, **universal optimality of `A₂` among planar lattices (Cohn–Kumar 2007, lattice case):** for every completely monotonic function `f` on `(0, ∞)` whose energy sum converges for a covolume-one planar lattice `Λ_τ`, the energy sum over the hexagonal lattice converges and satisfies `∑_{v ∈ Λ_ρ ∖ {0}} f(‖v‖²) ≤ ∑_{v ∈ Λ_τ ∖ {0}} f(‖v‖²)`, strictly whenever `f` is not identically zero and `τ ∉ SL₂(ℤ)·ρ`. Fourth, **higher-dimensional local extremality (Coulangeon 2006; Sarnak–Strömbergsson 2006; Coulangeon–Schürmann 2012):** on the unit-determinant symmetric space `SL_n(ℝ)/SO(n)`, every form whose nonempty shells are all spherical `2`-designs is a critical point of `Θ_A(t)` (`t > 0`) and `E_A(s)` (`s > n/2`); if its minimal shell is a spherical `4`-design (strongly perfect), it is a strict local minimum for sufficiently large `t` and `s`; if every nonempty shell is a spherical `4`-design, it is a strict local minimum of `E_A(s)` for every `s > n/2`; and the normalized lattices `A₂`, `D₄`, `E₈`, and the Leech lattice `Λ₂₄` are strict local minima of `Θ_A(t)` for every `t > 0`, of `E_A(s)` for every `s > n/2`, and of every convergent nonzero completely monotonic lattice energy.

This roadmap builds directly on [LatticePackingsAndPerfectForms](../LatticePackingsAndPerfectForms/README.md) (positive definite real forms, their inner product spaces, spherical designs, strong perfection, and Venkov's shell-design theorem for `E₈` and `Λ₂₄`), [ThetaSeries](../ThetaSeries/README.md) (lattice Poisson summation, dual lattices, and scalar theta series), and [SpecialFunctionsTheta](../SpecialFunctionsTheta/README.md) (Jacobi's triple product and logarithmic derivatives of Jacobi theta functions), alongside Tau Ceti's already-landed developments of Kronecker's first limit formula on the upper half-plane, Dedekind's eta transformation, meromorphic continuation, root and Leech lattices, and the open-half-line Hausdorff–Bernstein–Widder theorem. Downstream, it feeds non-lattice universal optimality via Fourier interpolation in dimensions `8` and `24`, spectral geometry of flat tori and height bounds on modular curves, and extremal Faltings-height estimates for elliptic curves.

Layer 0 establishes normalized lattice theta functions, Epstein zeta functions, their Mellin transform, Poisson inversion, meromorphic continuation, and the bridge to Kronecker's first limit formula and the flat-torus Laplacian determinant. Layer 1 develops `SL₂(ℤ)` fundamental-domain reduction, cusp coercivity, orbifold critical geometry at `i` and `ρ`, and the Jacobi theta monotonicity bounds. Layer 2 proves Montgomery's horizontal and vertical monotonicity theorems and the unique hexagonal minimum of `Θ_τ(t)`. Layer 3 deduces the Rankin–Cassels–Ennola–Diananda theorem for all `s > 0` (`s ≠ 1`) and the unique hexagonal maximum of `(Im τ)⁶ |Δ(τ)|` and `det'(Δ_{T_τ})`. Layer 4 applies the Hausdorff–Bernstein–Widder representation to prove universal optimality of `A₂` among planar lattices. Layer 5 carries out first- and second-variation analysis on `SL_n(ℝ)/SO(n)` via spherical `2`- and `4`-designs and establishes local universal optimality of `A₂`, `D₄`, `E₈`, and `Λ₂₄`.

## Conventions

1. **Forms and unit-determinant normalization.** `PosDefForm n` is Tau Ceti's `TauCeti.PosDefForm n` (`{A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}`), with quadratic evaluation `A[x] := A.eval x = xᵀ A x`, bilinear pairing `A[x, y] := A.pairing x y = xᵀ A y`, right congruence action `actGL U A = Uᵀ A U` of `GL_n(ℤ)`, positive scaling `smulPos c hc A = c • A`, and similarity `Similar A B`. The determinant-one hypersurface is `unitDetForms n := {A : PosDefForm n | A.val.det = 1}`, which parametrizes `SL_n(ℝ)/SO(n)` via Gram matrices `Mᵀ M` and carries the subspace topology of `PosDefForm n ⊆ Matrix (Fin n) (Fin n) ℝ`. For `n ≥ 1`, the determinant-one normalization of any `A : PosDefForm n` is `unitDetNormalize A := smulPos (A.val.det ^ (-(1 : ℝ) / n)) _ A`, which has determinant `1`, is invariant under positive scaling, and satisfies `unitDetNormalize (actGL U A) = actGL U (unitDetNormalize A)`. Norms are squared lengths, never halved.

2. **Real lattices and the form bridge.** A full lattice `L` in a finite-dimensional real inner product space `E` uses Mathlib's `IsZLattice ℝ L` and `DiscreteTopology L`, with dual `ZLattice.dual L` and covolume `ZLattice.covolume L` from Tau Ceti. Through `LatticePackingsAndPerfectForms §0.3`, `stdLattice A` is `ℤⁿ ⊂ FormSpace A` with `‖x‖² = A[x]` and covolume `√(det A)`, so `A ∈ unitDetForms n` corresponds precisely to a covolume-one Euclidean lattice.

3. **Normalized lattice theta function.** For `A : PosDefForm n` and real `t`, the lattice theta function is `formTheta A t := ∑' x : Fin n → ℤ, Real.exp (-π * t * A.eval (intCast x))`, where `intCast x i = (x i : ℝ)`. All analytic theorems carry the hypothesis `0 < t`; the exponent carries `π`, never `2π`, so that `(formTheta A t : ℂ) = ZLattice.thetaSeries (stdLattice A) ⟨Complex.I * t, ...⟩` on the nose. In rank two, for `τ ∈ ℍ`, the unit-determinant Gram form `planarForm τ : PosDefForm 2` has matrix `(Im τ)⁻¹ [[|τ|², Re τ], [Re τ, 1]]`, so `det (planarForm τ) = 1` and `(planarForm τ)[(m, n)] = |m τ + n|² / Im τ =: Q_τ(m, n)`. The planar theta function is `planarTheta τ t := formTheta (planarForm τ) t = ∑_{(m, n) ∈ ℤ²} exp(-π t |m τ + n|² / Im τ)`.

4. **Epstein zeta function and meromorphic continuation.** For `A : PosDefForm n` and `s : ℂ`, the Dirichlet-type series is `formEpsteinSeries A s := ∑' x : {x : Fin n → ℤ // x ≠ 0}, (A.eval (intCast x) : ℂ) ^ (-s)`, using the principal complex power of a positive real. The exponent is `-s` applied to the squared length `A[x] = ‖x‖²` (equivalently `‖x‖^{-2s}`), matching Tau Ceti's `UpperHalfPlane.epsteinZeta` and `TauCeti.LFunctions.epsteinZeta`. Its canonical meromorphic continuation to `ℂ` is `formEpstein A := TauCeti.meromorphicContinuation (n / 2 : ℝ) (formEpsteinSeries A)`, which lies in Mathlib's meromorphic normal form (`MeromorphicNFOn`: equal to its limit at removable singularities and `0` at poles); all pointwise identities are stated away from the pole `s = n/2`. The completed Epstein zeta function is `completedFormEpstein A := TauCeti.meromorphicContinuation (n / 2 : ℝ) (fun s => (π : ℂ) ^ (-s) * Complex.Gamma s * formEpsteinSeries A s)`. In rank two for real `s`, the real Epstein zeta series is Tau Ceti's `UpperHalfPlane.epsteinZeta τ s = ∑' p : ℤ × ℤ, (τ.im / ‖(p.1 : ℂ) * τ + p.2‖ ^ 2) ^ s` (`TauCeti.NumberTheory.ModularForms.DedekindEta.LimitFormula`), whose `(0, 0)` term is `0 ^ s = 0` for `s ≠ 0` and which equals `(formEpsteinSeries (planarForm τ) s).re` for every `s > 1`.

5. **Upper half-plane, fundamental domain, and orbifold points.** `ℍ` is Mathlib's `UpperHalfPlane`, with `SL(2, ℤ)` acting by Möbius transformations (`γ • τ`), closed fundamental domain `𝒟 = ModularGroup.fd = {τ ∈ ℍ | 1 ≤ |τ|² ∧ |Re τ| ≤ 1/2}`, open fundamental domain `𝒟ᵒ = ModularGroup.fdo`, square point `i = UpperHalfPlane.I`, and hexagonal point `ρ = UpperHalfPlane.ρ = -1/2 + i√3/2` (`|ρ| = 1`, `Im ρ = √3/2`). Write `𝒟₋ := {τ ∈ 𝒟 | τ.re ≤ 0}` and `𝒟₊ := {τ ∈ 𝒟 | 0 ≤ τ.re}` for the left and right halves of `𝒟`; reflection `τ ↦ -τ̄` swaps `𝒟₋` and `𝒟₊`, carrying `ρ ∈ 𝒟₋` to `ρ' = T • ρ = 1/2 + i√3/2 ∈ 𝒟₊`. Uniqueness statements on `ℍ` are always modulo the `SL(2, ℤ)`-orbit `SL(2, ℤ) · ρ` (`∃ γ : SL(2, ℤ), γ • ρ = τ`).

6. **Modular discriminant height and flat-torus Laplacian determinant.** `η = ModularForm.eta`, `Δ = ModularForm.discriminant = η²⁴`, and `UpperHalfPlane.logPeriod τ = log (4 π Im τ |η(τ)|⁴)` (Tau Ceti). The `SL(2, ℤ)`-invariant modular discriminant height is `discriminantHeight τ := τ.im ^ 6 * ‖ModularForm.discriminant τ‖`. On the flat unit-area two-torus `T_τ = ℝ² / Λ_τ` (`Λ_τ = (Im τ)^{-1/2}(ℤ τ + ℤ)`), the nonzero eigenvalues of `-Δ` are `4π² ‖w‖²` for `w ∈ Λ_τ^∨ ∖ {0}`, so the spectral zeta function is `ζ_{T_τ}(s) := (4π²)^{-s} formEpstein (planarForm τ) s`, and its zeta-regularized determinant is `det'(Δ_{T_τ}) := exp(-(deriv ζ_{T_τ} 0).re) = (Im τ) |η(τ)|⁴ = (discriminantHeight τ)^{1/6}`.

7. **Completely monotonic potentials and lattice energy.** Complete monotonicity on `(0, ∞)` is Tau Ceti's `TauCeti.IsCompletelyMonotoneOnIoi f` (`ContDiffOn ℝ ∞ f (Ioi 0)` and `0 ≤ (-1)^k * iteratedDeriv k f r` for all `k : ℕ`, `r > 0`), with open-half-line Laplace representation `TauCeti.RepresentsLaplaceOnIoi μ f` and `TauCeti.hausdorff_bernstein_widder_onIoi`. For a potential `f : ℝ → ℝ` evaluated on squared distances, the lattice energy is `latticeEnergy f A := ∑' x : {x : Fin n → ℤ // x ≠ 0}, f (A.eval (intCast x))`, and `planarEnergy f τ := latticeEnergy f (planarForm τ)`. Evaluating `f` on `‖v‖²` (rather than `‖v‖`) follows Cohn–Kumar (2007) and Tau Ceti's norm-never-halved convention; for example, the Gaussian potential `f(r) = e^{-π t r}` gives `latticeEnergy f A = formTheta A t - 1`, and the Riesz potential `f(r) = r^{-s}` gives the Epstein zeta function at `s`.

8. **Shells and all-shells spherical designs.** For `A : PosDefForm n` and `m : ℝ`, the norm-`m` shell is `shell A m := {x : Fin n → ℤ | A.eval (intCast x) = m}` (finite for every `m` by `LatticePackingsAndPerfectForms §1.1`). A positive-rank form `A` is an *all-shells spherical `t`-design* (`IsAllShellsDesign t A`) when for every `m > 0` with `shell A m` nonempty, the image of `shell A m` in `FormSpace A` is a spherical `t`-design on the sphere of radius `√m` (`LatticePackingsAndPerfectForms §5.1`). This is strictly stronger than `LatticePackingsAndPerfectForms §5.3`'s `IsDesignForm t A` (which tests only the minimal shell `S(A)`): every all-shells `2`-design is strongly eutactic and every all-shells `4`-design is strongly perfect, whereas a strongly perfect form whose higher shells are not `2`-designs need not be a critical point of `Θ_A(t)` at finite `t`. `Suggested.lean` states the same predicate as `IsAllShellsEvenDesign k A` with `2k` the design strength, so `IsAllShellsDesign 2 A = IsAllShellsEvenDesign 1 A` and `IsAllShellsDesign 4 A = IsAllShellsEvenDesign 2 A`, and writes `IsStronglyPerfectForm` for the local copy of `IsStronglyPerfect`.

9. **Local minimality on `SL_n(ℝ)/SO(n)`.** Because `PosDefForm n` already quotients out orthogonal rotations `O(n)` and `GL_n(ℤ)` acts properly discontinuously on `unitDetForms n`, a strict local minimum of `F : PosDefForm n → ℝ` on `unitDetForms n` at `A ∈ unitDetForms n` is expressed directly in Mathlib's filter vocabulary as `∀ᶠ B in 𝓝[unitDetForms n \ {A}] A, F A < F B` (which implies `IsLocalMinOn F (unitDetForms n) A`), without introducing a private strict-minimum predicate.

## Layer 0: Lattice theta functions, Epstein zeta functions, and Kronecker's first limit formula

### 0.1 Normalized theta functions of positive definite forms and planar lattices

Define `unitDetForms n`, `unitDetNormalize A` (for `n ≥ 1`), `formTheta A t`, `planarForm τ`, and `planarTheta τ t` as in the Conventions. Prove the foundational API:

- **Determinant normalization:** for `n ≥ 1` and `A : PosDefForm n`, `unitDetNormalize A ∈ unitDetForms n`, `unitDetNormalize (smulPos c hc A) = unitDetNormalize A`, and `unitDetNormalize (actGL U A) = actGL U (unitDetNormalize A)`; if `A ∈ unitDetForms n` then `unitDetNormalize A = A`.
- **Convergence, regularity, and invariances of `formTheta`:** for every `A : PosDefForm n` and `t > 0`, the defining series of `formTheta A t` is summable (from `ZLattice.summable_exp_neg_mul_norm_add_sq` in `FormSpace A`), `formTheta A t > 1` for `n ≥ 1` (`= 1` for `n = 0`), `t ↦ formTheta A t` is strictly decreasing and `C^∞` on `(0, ∞)` with `iteratedDeriv k (formTheta A) t = ∑' x, (-π * A[x]) ^ k * exp (-π * t * A[x])`, `formTheta (actGL U A) t = formTheta A t` for every `U ∈ GL_n(ℤ)`, `formTheta (smulPos c hc A) t = formTheta A (c * t)`, `formTheta (A ⊕ B) t = formTheta A t * formTheta B t`, and `(formTheta A t : ℂ) = ZLattice.thetaSeries (stdLattice A) ⟨Complex.I * t, ...⟩`.
- **Planar parametrization:** for `τ ∈ ℍ`, `planarForm τ ∈ unitDetForms 2`, `(planarForm τ)[(m, n)] = ‖m * τ + n‖² / τ.im`, and the map `τ ↦ planarForm τ` is a homeomorphism `ℍ ≃ₜ unitDetForms 2` with inverse `A = [[a, b], [b, c]] ↦ (b + i) / c`. For every `γ ∈ SL(2, ℤ)`, `planarForm (γ • τ) = actGL (γᵀ) (planarForm τ)`, whence `planarTheta (γ • τ) t = planarTheta τ t`. Under reflection `τ ↦ -τ̄`, `planarForm (-τ̄) = actGL (diag(1, -1)) (planarForm τ)`, whence `planarTheta (-τ̄) t = planarTheta τ t`.

*Needs:* LatticePackingsAndPerfectForms §§0.1, 0.3, 0.5; ThetaSeries §§2.1, 3.1; Tau Ceti `TauCeti.PosDefForm`, `TauCeti.PosDefForm.actGL`, `TauCeti.PosDefForm.smulPos`, `ZLattice.thetaSeries`, `ZLattice.summable_exp_neg_mul_norm_add_sq`; Mathlib `UpperHalfPlane`, `ModularGroup.im_smul_eq_div_normSq`, `Matrix.PosDef.det_pos`.

**Checks.**
- In rank `0`, `formTheta A t = 1` for all `t > 0`; for `A = [1]`, `formTheta [1] t = ∑_{n ∈ ℤ} exp(-π t n²)`.
- For `τ = i`, `planarForm i = I₂` and `planarTheta i t = (formTheta [1] t)²`.
- For `τ = ρ = -1/2 + i√3/2`, `planarForm ρ = (1/√3) • [[2, -1], [-1, 2]]`, which has determinant `(4 - 1)/3 = 1` and is `GL₂(ℤ)`-congruent via `diag(1, -1)` to `unitDetNormalize A₂ = (1/√3) • [[2, 1], [1, 2]]`.
- For `γ = T = [[1, 1], [0, 1]]`, `planarForm (T • τ)` evaluates at `(m, n)` to `|m(τ + 1) + n|² / Im τ = |m τ + (m + n)|² / Im τ = (planarForm τ)[Tᵀ (m, n)]`; using `actGL γ` in place of `actGL (γᵀ)` fails on `T` at `(1, 0)`.
- For `A = [[a, b], [b, c]] ∈ unitDetForms 2`, setting `τ = (b + i) / c` gives `Im τ = 1/c` and `|τ|² / Im τ = (b² + 1)/c = a`, recovering `A` exactly.

### 0.2 Poisson summation and the theta functional equation

For every positive definite form `A : PosDefForm n` (`n ≥ 1`) and every `t > 0`, prove the **theta inversion law**:
```text
formTheta A t = (det A)^(-1/2) * t^(-n/2) * formTheta A⁻¹ (1 / t).
```
Route: apply Tau Ceti's lattice Poisson summation (`SchwartzMap.tsum_eq_tsum_dual_fourier`) to the real Gaussian `x ↦ exp(-π t ‖x‖²)` on `FormSpace A` with the Fourier transform `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul` at `i t`, the covolume `√(det A)` (`LatticePackingsAndPerfectForms §0.3`), and the linear isometry `(stdLattice A)^∨ ≃ₗᵢ stdLattice A⁻¹` (`LatticePackingsAndPerfectForms §0.5`). Unlike `ZLattice.thetaSeries_S_smul`, this holds in every positive rank `n`, even or odd.

Deduce the **asymptotic estimates** and the **planar self-duality law**:
- For `A ∈ unitDetForms n`, `formTheta A (1 / t) = t^(n/2) * formTheta A⁻¹ t`.
- In rank two, for every `A ∈ unitDetForms 2`, the symplectic matrix `J = [[0, -1], [1, 0]] ∈ SL₂(ℤ)` satisfies `actGL J A = A⁻¹`; hence for every `τ ∈ ℍ` and `t > 0`,
  ```text
  planarTheta τ (1 / t) = t * planarTheta τ t.
  ```
- **Exponential decay:** for every `A : PosDefForm n` (`n ≥ 1`), there exist constants `C > 0` depending only on `A` such that `0 < formTheta A t - 1 ≤ C * exp(-π * A.min * t)` for all `t ≥ 1`, and `formTheta A t - (det A)^(-1/2) * t^(-n/2) = O(t^(-n/2) * exp(-π * A⁻¹.min / t))` as `t → 0⁺`.

*Needs:* §0.1; LatticePackingsAndPerfectForms §§0.5, 1.1; ThetaSeries §§1.1, 1.6, 2.3; Tau Ceti `SchwartzMap.tsum_eq_tsum_dual_fourier`, `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul`, `ZLattice.covolume_dual`; Mathlib `Matrix.PosDef.inv`.

**Checks.**
- At `n = 1` and `A = [1]`, `formTheta [1] (1/t) = √t * formTheta [1] t`, agreeing with Mathlib's `jacobiTheta_S_smul` at `τ = i t`.
- At `A = diag(1, 4)` (`det A = 4`), `A⁻¹ = diag(1, 1/4)` and `formTheta A t = (1/2) * t⁻¹ * formTheta A⁻¹ (1/t)`; omitting `(det A)^(-1/2)` fails at `t = 1`.
- For `A = [[a, b], [b, c]]` with `ac - b² = 1` and `J = [[0, -1], [1, 0]]`, `Jᵀ A J = [[c, -b], [-b, a]] = A⁻¹`, proving self-duality of every determinant-one binary form.

### 0.3 Epstein zeta functions: Mellin transform, meromorphic continuation, residue, and functional equation

Define `formEpsteinSeries A s`, `formEpstein A`, and `completedFormEpstein A` as in the Conventions. For every positive rank `n ≥ 1` and `A : PosDefForm n`, prove:

- **Convergence and elementary laws:** `formEpsteinSeries A s` converges absolutely for `Re s > n/2` (`ZLattice.summable_norm_rpow`), is holomorphic on `{s | n/2 < s.re}`, is `GL_n(ℤ)`-invariant, scales as `formEpsteinSeries (smulPos c hc A) s = c^(-s) * formEpsteinSeries A s`, and in rank two agrees with Tau Ceti's real Epstein zeta function: `(formEpsteinSeries (planarForm τ) (s : ℂ)).re = UpperHalfPlane.epsteinZeta τ s` (with zero imaginary part) for all real `s > 1`.
- **Mellin transform:** for `Re s > n/2`,
  ```text
  mellin (fun t => (formTheta A t - 1 : ℂ)) s = (π : ℂ)^(-s) * Complex.Gamma s * formEpsteinSeries A s,
  ```
  via Mathlib's `hasSum_mellin_pi_mul`.
- **Riemann's split-Mellin representation and meromorphic continuation:** splitting the Mellin integral at `t = 1` and applying `§0.2` on `(0, 1]` yields for `Re s > n/2`
  ```text
  (π : ℂ)^(-s) * Complex.Gamma s * formEpsteinSeries A s
    = (det A)^(-1/2) / (s - n/2) - 1 / s
      + ∫ t in Ioi 1, (formTheta A t - 1 : ℂ) * (t : ℂ)^(s - 1)
      + (det A)^(-1/2) * ∫ t in Ioi 1, (formTheta A⁻¹ t - 1 : ℂ) * (t : ℂ)^(n/2 - s - 1).
  ```
  Both integrals on `(1, ∞)` define entire functions of `s ∈ ℂ` by the exponential decay of `§0.2`. Hence `completedFormEpstein A` is meromorphic on `ℂ` with only simple poles at `s = 0` (residue `-1`) and `s = n/2` (residue `(det A)^(-1/2)`), and `formEpstein A` is holomorphic on `ℂ ∖ {n/2}`, equals `formEpsteinSeries A` on `Re s > n/2`, has a simple pole at `s = n/2` of residue
  ```text
  lim_{s → n/2} (s - n/2) * formEpstein A s = π^(n/2) / (Gamma (n/2) * √(det A)),
  ```
  satisfies `formEpstein A 0 = -1` (independent of `A`), and vanishes at every negative integer `s = -k` (`k ≥ 1`).
- **Functional equation:** for all `s ∈ ℂ ∖ {0, n/2}` (and as meromorphic normal forms everywhere on `ℂ`),
  ```text
  completedFormEpstein A (n/2 - s) = (det A)^(-1/2) * completedFormEpstein A⁻¹ s.
  ```
- **Planar entire difference formula:** for `τ₁, τ₂ ∈ ℍ`, `completedFormEpstein (planarForm τ) (1 - s) = completedFormEpstein (planarForm τ) s` for `s ≠ 0, 1`, and the difference of two completed planar Epstein zeta functions extends to an entire function given for all `s ∈ ℂ` by
  ```text
  completedFormEpstein (planarForm τ₁) s - completedFormEpstein (planarForm τ₂) s
    = ∫ t in Ioi 1, ((planarTheta τ₁ t - planarTheta τ₂ t : ℝ) : ℂ) * ((t : ℂ)^s + (t : ℂ)^(1 - s)) / t.
  ```

*Needs:* §§0.1–0.2; Tau Ceti `TauCeti.meromorphicContinuation`, `TauCeti.meromorphicNFOn_meromorphicContinuation`, `TauCeti.meromorphicContinuation_eqOn`, `UpperHalfPlane.epsteinZeta`, `UpperHalfPlane.hasSum_epsteinZeta`; Mathlib `hasSum_mellin_pi_mul`, `WeakFEPair`, `ZLattice.summable_norm_rpow`, `Complex.Gamma`.

**Checks.**
- In rank `1` with `A = [1]`, `formEpstein [1] s = 2 * riemannZeta (2 * s)` for `s ≠ 1/2`, with residue `π^(1/2) / Γ(1/2) = 1` at `s = 1/2`, value `2 * ζ(0) = -1` at `s = 0`, and trivial zeros at `s = -1, -2, …`.
- At `τ = i`, `formEpstein (planarForm i) s` has residue `π` at `s = 1` (matching `UpperHalfPlane.tendsto_sub_one_mul_epsteinZeta`), equals `4 ζ(s) L(s, χ_{-4})` on `Re s > 1`, and equals `-1` at `s = 0`.
- At `τ = ρ`, `formEpstein (planarForm ρ) s = 6 * (√3/2)^s * ζ(s) * L(s, χ_{-3})` on `Re s > 1`, with residue `6 * (√3/2) * (π / (3√3)) = π` at `s = 1` and value `6 * (-1/2) * (1/3) = -1` at `s = 0`.
- The difference formula holds for real `s = 1` (where the individual poles `1/(s-1)` cancel) and gives `0` when `τ₁ = τ₂`.

### 0.4 Kronecker's first limit formula, modular discriminant height, and the flat-torus Laplacian determinant

Connect Tau Ceti's `UpperHalfPlane.tendsto_epsteinZeta_sub` and `UpperHalfPlane.logPeriod` to `formEpstein (planarForm τ)`, `discriminantHeight τ`, and the spectral zeta function of the flat unit-area two-torus:

- **Discriminant height identity:** prove `discriminantHeight τ > 0`, `discriminantHeight (γ • τ) = discriminantHeight τ` for all `γ ∈ SL(2, ℤ)`, `discriminantHeight (-τ̄) = discriminantHeight τ`, and
  ```text
  UpperHalfPlane.logPeriod τ = Real.log (4 * π) + (1 / 6) * Real.log (discriminantHeight τ).
  ```
- **Constant-term comparison:** from `UpperHalfPlane.tendsto_epsteinZeta_sub`, deduce
  ```text
  lim_{s → 1⁺} (UpperHalfPlane.epsteinZeta τ s - π / (s - 1))
    = 2 * π * (eulerMascheroniConstant - Real.log 2) - (π / 6) * Real.log (discriminantHeight τ),
  ```
  and combine with the planar difference formula of `§0.3` at `s → 1` to prove the **exact integral identity** for all `τ₁, τ₂ ∈ ℍ`:
  ```text
  (1 / 6) * Real.log (discriminantHeight τ₁ / discriminantHeight τ₂)
    = UpperHalfPlane.logPeriod τ₁ - UpperHalfPlane.logPeriod τ₂
    = ∫ t in Ioi 1, (planarTheta τ₂ t - planarTheta τ₁ t) * (1 + 1 / t).
  ```
- **Derivative at `s = 0` and zeta-regularized Laplacian determinant:** from the functional equation `§0.3` and the constant term at `s = 1`, prove
  ```text
  deriv (formEpstein (planarForm τ)) 0 = -((Real.log (4 * π ^ 2 * τ.im * ‖ModularForm.eta τ‖ ^ 4) : ℝ) : ℂ),
  ```
  and hence for the flat-torus spectral zeta function `ζ_{T_τ}(s) := (4 * π ^ 2 : ℂ)^(-s) * formEpstein (planarForm τ) s`,
  ```text
  deriv ζ_{T_τ} 0 = -((Real.log (τ.im * ‖ModularForm.eta τ‖ ^ 4) : ℝ) : ℂ),
  ```
  so that `det'(Δ_{T_τ}) := Real.exp (-(deriv ζ_{T_τ} 0).re) = τ.im * ‖ModularForm.eta τ‖ ^ 4 = (discriminantHeight τ) ^ (1 / 6 : ℝ)`.

*Needs:* §0.3; Tau Ceti `UpperHalfPlane.epsteinZeta`, `UpperHalfPlane.logPeriod`, `UpperHalfPlane.logPeriod_smul`, `UpperHalfPlane.tendsto_epsteinZeta_sub`, `UpperHalfPlane.tendsto_sub_one_mul_epsteinZeta`, `TauCeti.ModularForm.eta_smul`; Mathlib `ModularForm.discriminant`, `ModularForm.eta_ne_zero`, `Real.hasDerivAt_Gamma_one`.

**Checks.**
- At `τ = i`, `4 π² |η(i)|⁴ = Γ(1/4)⁴ / (4π)` and `det'(Δ_{T_i}) = |η(i)|⁴ = Γ(1/4)⁴ / (16 π³)`, agreeing with the direct evaluation of `4 ζ'(0) L(0, χ_{-4}) + 4 ζ(0) L'(0, χ_{-4})`.
- Note the sign in `logPeriod` versus `E_τ(s)`: `discriminantHeight τ → 0` as `Im τ → ∞` while `E_τ(s) → +∞`, confirming that minimizing `E_τ` corresponds to **maximizing** `discriminantHeight` and **maximizing** `det'(Δ_{T_τ})`.
- Swapping `τ₁` and `τ₂` negates both sides of the integral identity.

## Layer 1: `SL₂(ℤ)` fundamental-domain geometry, orbifold stationarity, and Jacobi theta monotonicity

### 1.1 Fundamental-domain reduction, reflection symmetry, cusp coercivity, and attainment

Develop the reduction and compactness package on `ℍ` for `SL(2, ℤ)`- and reflection-invariant lattice functionals:

- **Half fundamental domain:** prove that every `τ ∈ ℍ` is equivalent under `SL(2, ℤ)` and the reflection `τ ↦ -τ̄` to a point in `𝒟₋ = {τ ∈ ℍ | 1 ≤ |τ|² ∧ -1/2 ≤ Re τ ≤ 0}` (and symmetrically to a point in `𝒟₊ = {τ ∈ ℍ | 1 ≤ |τ|² ∧ 0 ≤ Re τ ≤ 1/2}`). Prove that inside `𝒟`, `τ ∈ SL(2, ℤ) · ρ ↔ τ = ρ ∨ τ = T • ρ`, and inside `𝒟₋`, `τ ∈ SL(2, ℤ) · ρ ↔ τ = ρ` (unique representative of the hexagonal orbit in `𝒟₋`, with `Im τ ≥ √3/2` for all `τ ∈ 𝒟` and equality on `𝒟₋` only at `ρ`).
- **Cusp coercivity:** prove for every `τ ∈ ℍ`:
  - `planarTheta τ t ≥ √(τ.im / t)` and `planarTheta τ t ≥ 1 + 2 * exp(-π * t / τ.im)` for every `t > 0`, so `planarTheta τ t → +∞` as `τ.im → ∞`;
  - `UpperHalfPlane.epsteinZeta τ s ≥ 2 * (riemannZeta (2 * s)).re * τ.im ^ s` for every `s > 1`, so `UpperHalfPlane.epsteinZeta τ s → +∞` as `τ.im → ∞`;
  - `discriminantHeight τ ≤ C * τ.im ^ 6 * exp(-2 * π * τ.im)` for `τ.im ≥ √3/2`, so `discriminantHeight τ → 0` as `τ.im → ∞`.
- **Existence of global extrema:** prove that `{τ ∈ 𝒟₋ | τ.im ≤ Y}` is compact for every `Y ≥ √3/2`, and deduce that `planarTheta · t` (`t > 0`) and `UpperHalfPlane.epsteinZeta · s` (`s > 1`) attain global minima on `ℍ`, and `discriminantHeight` attains a global maximum on `ℍ`.

*Needs:* §§0.1, 0.4; Mathlib `ModularGroup.fd`, `ModularGroup.exists_smul_mem_fd`, `ModularGroup.three_le_four_mul_im_sq_of_mem_fd`, `UpperHalfPlane.ρ`, `IsCompact.exists_isMinOn`, `IsCompact.exists_isMaxOn`.

**Checks.**
- `ρ ∈ 𝒟₋` and `T • ρ = 1/2 + i√3/2 ∈ 𝒟₊ ∖ 𝒟₋`; restricting to `𝒟` alone leaves two representatives of `SL(2, ℤ) · ρ`, whereas `𝒟₋` leaves one.
- For `τ = i y` and `t = 1`, `planarTheta (i y) 1 = θ₃(y) θ₃(1/y) ≥ √y`, tending to `+∞` as `y → ∞` and as `y → 0⁺`.
- Without the upper truncation `τ.im ≤ Y`, `𝒟₋` is noncompact and admits the sequence `i n` along which `discriminantHeight (i n) → 0`.

### 1.2 Smoothness, orbifold stationarity, Hessian constraints at `i` and `ρ`, and the square-lattice saddle point

Work in real coordinates `(x, y) = (τ.re, τ.im) ∈ ℝ × (0, ∞)` on `ℍ`:

- **Smoothness and termwise differentiation:** prove that `(x, y) ↦ planarTheta (x + iy) t` (`t > 0`), `(x, y) ↦ UpperHalfPlane.epsteinZeta (x + iy) s` (`s > 1`, and the continued `formEpstein` away from `s = 1`), and `(x, y) ↦ discriminantHeight (x + iy)` are `C^∞` on `ℝ × (0, ∞)`, with termwise partial derivatives of all orders for `planarTheta` and `epsteinZeta`.
- **Orbifold stationarity and Hessian symmetry:** for any `C¹` function `F : ℍ → ℝ` invariant under `SL(2, ℤ)`, prove `∇F(i) = 0` (from `S • i = i` with `S'(i) = -1`) and `∇F(ρ) = 0` (from `(S T) • ρ = ρ` with `(ST)'(ρ) = e^{2πi/3}`). If `F` is `C²` and also invariant under reflection `τ ↦ -τ̄`, prove that its Hessian at `i` is diagonal (`∂_x ∂_y F(i) = 0`) and its Hessian at `ρ` is isotropic (`∂_x² F(ρ) = ∂_y² F(ρ)` and `∂_x ∂_y F(ρ) = 0`).
- **Radial vanishing on the unit arc:** for any `C¹` function `F : ℍ → ℝ` invariant under `S` and reflection `τ ↦ -τ̄`, prove `F(r e^{iθ}) = F(r⁻¹ e^{iθ})` for all `r > 0, θ ∈ (0, π)`, and hence the radial derivative vanishes along the unit circle: `x ∂_x F + y ∂_y F = 0` whenever `x² + y² = 1`.
- **Square-lattice saddle point:** for every `t > 0`, prove at `τ = i` that `∂_x² (planarTheta · t)(i) < 0` (by 1D Poisson summation on the `n`-sum, giving `-4π² t^(-1/2) ∑_{m,k ∈ ℤ} m² k² exp(-π t m² - π k² / t) < 0`) while `(∂_x² + ∂_y²)(planarTheta · t)(i) = 2 t Θ_i'(t) + t² Θ_i''(t) > 0` (from `2π t - 4 > 0` for `t ≥ 1` and self-duality `§0.2`), whence `∂_y² (planarTheta · t)(i) > 0`. Conclude that `i` is a nondegenerate saddle point of `planarTheta · t` for every `t > 0` and (by Mellin transform `§0.3`) of `UpperHalfPlane.epsteinZeta · s` for every `s > 1`.

*Needs:* §§0.1–0.3, 1.1; Mathlib `UpperHalfPlane.I`, `UpperHalfPlane.ρ`, `ModularGroup.S`, `ModularGroup.T`, `fderiv`, `HasDerivAt`, `Real.tsum_eq_tsum_fourier`.

**Checks.**
- At `τ = i` and `t = 1`, the `(m, k) = (±1, ±1)` terms already bound `∂_x² Θ(i) ≤ -16π² e^{-2π} < 0`, confirming that `i` is not a local minimum.
- Along `x² + y² = 1` with `0 < x < 1/2`, the identity `x ∂_x F + y ∂_y F = 0` yields `d/dx F(x + i√(1-x²)) = y⁻² ∂_x F`, so the sign of the derivative along the unit arc matches the sign of `∂_x F`.
- At `τ = ρ`, `120°` rotational symmetry rules out any saddle point (`∂_x² F(ρ) = ∂_y² F(ρ)`), whereas at `τ = i`, `180°` symmetry permits `∂_x² F(i) < 0 < ∂_y² F(i)`.

### 1.3 Row Poisson decomposition, Jacobi theta product derivatives, and shifted-theta comparison bounds

Build the one-dimensional Jacobi theta analysis underlying Montgomery (1988, Lemmas 1–3, pp. 76–80):

- **Shifted 1D theta function:** define `shiftedTheta (a u : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-π * a * (n + u) ^ 2)` for `a > 0`, `u ∈ ℝ`. Prove periodicity `shiftedTheta a (u + 1) = shiftedTheta a u`, evenness `shiftedTheta a (-u) = shiftedTheta a u`, 1D Poisson summation
  ```text
  shiftedTheta a u = a^(-1/2) * ∑' k : ℤ, Real.exp (-π * k ^ 2 / a) * Real.cos (2 * π * k * u),
  ```
  and the **row decomposition** of `planarTheta (x + iy) t`:
  ```text
  planarTheta (x + iy) t = ∑' m : ℤ, Real.exp (-π * t * y * m ^ 2) * shiftedTheta (t / y) (m * x).
  ```
- **Jacobi triple product and strict monotonicity in `u`:** identify `shiftedTheta a u` with `a^(-1/2) * (TauCeti.jacobiThetaThree (π * u) (I / a)).re`, and deduce from Jacobi's triple product (`SpecialFunctionsTheta §4.1`) and its logarithmic derivative (`SpecialFunctionsTheta §5.1`) that for every `a > 0` and every `u ∈ (0, 1/2)`,
  ```text
  deriv (shiftedTheta a) u < 0,
  ```
  specifically `-deriv (shiftedTheta a) u / (shiftedTheta a u) = 4 * π * sin (2 * π * u) * ∑_{n ≥ 1} q^(2n - 1) / (1 + 2 q^(2n - 1) cos (2 * π * u) + q^(4n - 2)) > 0` with `q = exp(-π / a)`.
- **Uniform two-sided comparison bounds (Montgomery 1988, Lemmas 1–2):** prove explicit uniform lower and upper bounds for `-deriv (shiftedTheta a) u / Real.sin (2 * π * u)` on `u ∈ (0, 1/2)` in both regimes `0 < a ≤ 1` (via the Poisson cosine series, dominated by `k = 1`) and `a ≥ 1` (via the spatial Gaussian derivative series, dominated by `n = 0, -1`), together with the uniform ratio bound `|deriv (shiftedTheta a) (m * x)| ≤ m * C(a) * (-deriv (shiftedTheta a) x)` for all integers `m ≥ 2` and `x ∈ (0, 1/2)` with an explicit constant `C(a)` controlled uniformly for `a > 0`.
- **Parity splitting on the vertical line `Re τ = ±1/2`:** prove for every `y > 0` and `t > 0` that
  ```text
  planarTheta (1/2 + iy) t = θ₃(4 t y) * θ₃(t / y) + θ₂(4 t y) * θ₂(t / y)
                           = √(y / t) * (θ₃(4 t y) * θ₃(y / t) + θ₂(4 t y) * θ₄(y / t)),
  ```
  where `θ₃(a) = shiftedTheta a 0`, `θ₂(a) = shiftedTheta a (1/2)`, and `θ₄(a) = ∑_{n ∈ ℤ} (-1)^n exp(-π a n²)`, and record the `SL₂(ℤ)`-inversion symmetry `planarTheta (1/2 + iy) t = planarTheta (1/2 + i / (4 y)) t` coming from `[[1, -1], [2, -1]] ∈ SL(2, ℤ)`.

*Needs:* §§0.1–0.2; SpecialFunctionsTheta §§4.1, 5.1; Mathlib `Real.tsum_eq_tsum_fourier`, `Real.sin_pos_of_pos_of_lt_pi`.

**Checks.**
- At `u = 0` and `u = 1/2`, `deriv (shiftedTheta a) u = 0` by evenness and periodicity; strict negativity holds precisely on `(0, 1/2)`.
- For `m ≥ 1` and `x ∈ (0, 1/2)`, `|sin(2π m x)| ≤ m sin(2π x)` (induction on `m`), which is what allows the `sin(2π x)` factor to cancel uniformly as `x → 0⁺` and `x → 1/2⁻`.
- On `Re τ = 1/2`, the matrix `γ = [[1, -1], [2, -1]]` has `det γ = 1` and `γ • (1/2 + i y) = 1/2 + i / (4 y)`, fixing `y = 1/2` (which is `(T S T) • i`, the square orbit) and sending `y = √3/2` to `y = 1/(2√3)`.

## Layer 2: Montgomery's theorem (1988) on minimal planar theta functions

### 2.1 Strict horizontal monotonicity on `{0 < Re τ < 1/2, Im τ ≥ 1/2}` and arc monotonicity

Prove **Montgomery's horizontal monotonicity theorem** (Montgomery 1988, Lemma 4, pp. 80–81): for every `t > 0`, every `y ≥ 1/2`, and every `x ∈ (0, 1/2)`,
```text
deriv (fun u => planarTheta (u + iy) t) x < 0.
```
Symmetrically, by reflection `x ↦ -x`, for every `t > 0`, `y ≥ 1/2`, and `x ∈ (-1/2, 0)`,
```text
0 < deriv (fun u => planarTheta (u + iy) t) x.
```
Route: by self-duality `planarTheta τ (1/t) = t * planarTheta τ t` (`§0.2`), the sign of `∂_x planarTheta (x + iy) t` is unchanged under `t ↦ 1/t`, reducing immediately to `t ≥ 1`. Differentiating the row decomposition (`§1.3`) termwise gives
```text
∂_x planarTheta (x + iy) t = 2 * ∑_{m ≥ 1} m * exp(-π * t * y * m ^ 2) * deriv (shiftedTheta (t / y)) (m * x).
```
For `t ≥ 1` and `y ≥ 1/2`, the `m = 1` term is strictly negative (`§1.3`) and the Gaussian decay `exp(-π t y (m² - 1)) ≤ exp(-3π/2)` together with the uniform comparison bound of `§1.3` makes the `m = 1` term strictly exceed the sum of absolute values of all `m ≥ 2` terms uniformly over `x ∈ (0, 1/2)`.

Deduce the **horizontal comparison** and **unit-arc monotonicity**:
- For every `t > 0`, `y ≥ 1/2`, and `|x| ≤ 1/2`, `planarTheta (-1/2 + iy) t = planarTheta (1/2 + iy) t ≤ planarTheta (x + iy) t`, with strict inequality whenever `|x| < 1/2`.
- Along the circular boundary arc `|τ| = 1`, `0 < Re τ < 1/2` (equivalently `-1/2 < Re τ < 0`), `§1.2`'s radial-vanishing identity `x ∂_x Θ + y ∂_y Θ = 0` yields `d/dx (planarTheta (x + i√(1-x²)) t) = (1 - x²)^{-1} ∂_x Θ < 0`, so `planarTheta · t` decreases strictly along the unit arc from `i` to `ρ` (and from `i` to `T • ρ`).

*Needs:* §§0.2, 1.2, 1.3.

**Checks.**
- The bound `y ≥ 1/2` is what the reduction in `§2.3` uses (points of the fundamental domain have `Im τ ≥ √3/2`); it is not claimed to be sharp. Montgomery remarks (p. 80) that numerical experiments suggest `y ≥ √3/6`, which would be best possible. Some lower bound is needed: at `y = 1/5`, `t = 1`, `x = 0.445` the derivative `∂_x planarTheta (x + iy) t` is positive (`≈ +0.37`).
- At `y = 1`, horizontal monotonicity gives `planarTheta (-1/2 + i) t < planarTheta i t` for every `t > 0`, confirming that `i` is not minimal even on the horizontal line `Im τ = 1`.
- Along the unit arc, `planarTheta ρ t < planarTheta i t` for every `t > 0`.

### 2.2 Strict vertical monotonicity along the hexagonal boundary `{Re τ = ±1/2, Im τ > √3/2}`

Prove **Montgomery's vertical boundary monotonicity theorem** (Montgomery 1988, Lemmas 5–7, pp. 82–84; the case Re τ = 1/2 of Lemma 7): for every `t > 0` and every `y > √3/2`,
```text
0 < deriv (fun v => planarTheta (-1/2 + iv) t) y,
```
and identically along `Re τ = +1/2`.

Route (Montgomery's): by self-duality (`§0.2`) reduce to `t ≥ 1`. The proof has three steps.
- **Differential inequality (Lemma 5).** For `0 ≤ x ≤ 1/2` and `x² + y² ≥ 1`, prove `∂²_y Θ + (2 / y) ∂_y Θ > 0`. Differentiating the double series termwise, with Montgomery's indexing `Q = n² y + (m − n x)² / y`, writes the left side as `Σ₁ − Σ₂` with `Σ₁ = (π t)² ∑ (n² − (m − n x)² / y²)² e^{−π t Q}` and `Σ₂ = (2 π t / y) ∑ n² e^{−π t Q}`; the four terms `(m, n) = (±1, 0)` and `(0, ±1)` of `Σ₁` already exceed the whole of `Σ₂`, by the explicit estimate of Montgomery (16), which reduces to an inequality between two elementary functions of `x` on `[0, 1/2]` with values `≥ 2π` on one side and `≤ 4.76` on the other.
- **Boundary value on the unit arc.** For `|τ| = 1`, `0 ≤ Re τ ≤ 1/2`, the radial identity `x ∂_x Θ + y ∂_y Θ = 0` (`§1.2`) and `§2.1` give `∂_y Θ = −(x / y) ∂_x Θ ≥ 0`, with equality exactly at `τ = i` and `τ = 1/2 + i√3/2`.
- **Propagation (Lemma 6).** If `f'(y) + (2 / y) f(y) > 0` for `y ≥ y₀ > 0` and `f(y₀) ≥ 0`, then `(y² f)' > 0`, so `f(y) > 0` for `y > y₀`. Apply this to `f(y) = ∂_y Θ(x + iy)` on each vertical line `0 ≤ x ≤ 1/2`, starting from the arc point `y₀ = √(1 − x²)`. The case `x = 1/2` is the statement above; the general case is Montgomery's Lemma 7.

The endpoint `y = √3/2` is where every contribution to `∂_y Θ` vanishes, so a termwise comparison of the six shortest vectors against the tail cannot be made uniform there; the second-order inequality is what carries the argument through the endpoint.

An alternative for the comparison alone (it gives `planarTheta ρ t < planarTheta (1/2 + iy) t` but not the sign of the derivative): for `√3/2 < y ≤ 1 + √3/2` the point `−1/(1/2 + iy) = x' + iy'` has `−1/2 < x' < 0` and `1/2 ≤ y' < √3/2`, so `§2.1` gives `planarTheta (x' + iy') t > planarTheta (−1/2 + iy') t`, and `−1/2 + iy'` is `SL(2, ℤ)`-equivalent (by `τ ↦ −1/(τ + 1)`, which fixes `ρ`) to a point of the unit arc between `i` and `ρ`, where `§2.1` gives `planarTheta · t ≥ planarTheta ρ t`. For `y > 1 + √3/2` and `t ≥ 1` the row `m = 0` alone gives `planarTheta (1/2 + iy) t ≥ 1 + 2 e^{−π t / y} > 1 + 7 e^{−2π t / √3} ≥ planarTheta ρ t`.

Deduce that for every `t > 0` and every `y ≥ √3/2`, `planarTheta ρ t ≤ planarTheta (-1/2 + iy) t`, with strict inequality whenever `y > √3/2`.

*Needs:* §§0.2, 1.2, 1.3.

**Checks.**
- At `y = √3/2`, `deriv (fun v => planarTheta (-1/2 + iv) t) (√3/2) = 0` by orbifold stationarity (`§1.2`), so the inequality is sharp at the endpoint `y = √3/2`.
- At `y = 1/2` (outside `y > √3/2`), `1/2 + i/2 = (T S T) • i` is a local maximum along `Re τ = 1/2`, so `∂_y Θ < 0` on `(1/2, √3/2)` and `y > √3/2` cannot be weakened.

### 2.3 Montgomery's global hexagonal minimum and strict `SL₂(ℤ)`-uniqueness

Prove **Montgomery's theorem** (Montgomery 1988, Theorem 1, p. 75): for every `τ ∈ ℍ` and every `t > 0`,
```text
planarTheta UpperHalfPlane.ρ t ≤ planarTheta τ t,
```
with equality if and only if `∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ`.

Route: by `§1.1`, move `τ` via `SL(2, ℤ)` and reflection `τ ↦ -τ̄` (which both preserve `planarTheta · t` and preserve the `SL(2, ℤ)`-orbit of `ρ`, since `-ρ̄ = T • ρ`) into `𝒟₋ = {z ∈ ℍ | 1 ≤ |z|² ∧ -1/2 ≤ Re z ≤ 0}`, where `Im z ≥ √3/2 > 1/2`. Apply `§2.1` horizontally to pass from `z = x + i y` to `-1/2 + i y` (strictly decreasing if `x > -1/2`), then apply `§2.2` vertically to pass from `-1/2 + i y` to `ρ = -1/2 + i√3/2` (strictly decreasing if `y > √3/2`). Equality holds iff `x = -1/2` and `y = √3/2`, i.e., `z = ρ`, which by `§1.1` holds iff `τ ∈ SL(2, ℤ) · ρ`.

Restate on `PosDefForm 2`: for every `A ∈ unitDetForms 2` and every `t > 0`, `formTheta (planarForm ρ) t ≤ formTheta A t`, with equality iff `A` is `GL₂(ℤ)`-congruent to `planarForm ρ` (equivalently `Similar A (gramForm A₂)`).

*Needs:* §§0.1, 1.1, 2.1, 2.2.

**Checks.**
- For `τ = T • ρ = 1/2 + i√3/2`, equality holds and `T • ρ ∈ SL(2, ℤ) · ρ`; uniqueness must be modulo `SL(2, ℤ)`, not literal equality `τ = ρ`.
- For `τ = i`, `planarTheta ρ t < planarTheta i t` strictly for every `t > 0`; at `t = 1`, `Θ_ρ(1) ≈ 1.15960 < 1.18034 ≈ Θ_i(1)`.
- For `t ≤ 0`, the series diverges (`t = 0` gives `∑ 1`), so `0 < t` is required.

## Layer 3: The Rankin–Cassels–Ennola–Diananda theorem and the modular discriminant height maximum

### 3.1 Unique hexagonal minimum of the planar Epstein zeta function for all `s > 1` and all continued `s > 0` (`s ≠ 1`)

Prove the **Rankin–Cassels–Ennola–Diananda theorem** (Rankin 1953; Cassels 1959; Ennola 1964; Diananda 1964; Montgomery 1988, p. 75, the consequence of Theorem 1 drawn from formula (3)) in both the convergent half-line and full positive continued-line forms:

- **Convergent range (`s > 1`):** for every `τ ∈ ℍ` and every real `s > 1`,
  ```text
  UpperHalfPlane.epsteinZeta UpperHalfPlane.ρ s ≤ UpperHalfPlane.epsteinZeta τ s,
  ```
  with equality if and only if `∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ`.
- **Full positive real range via meromorphic continuation (`s > 0`, `s ≠ 1`):** for every `τ ∈ ℍ` and every real `s > 0` with `s ≠ 1`,
  ```text
  (formEpstein (planarForm UpperHalfPlane.ρ) s).re ≤ (formEpstein (planarForm τ) s).re,
  ```
  with equality if and only if `∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ` (and both values are real).

Route: for all real `s`, the planar entire difference formula of `§0.3` gives
```text
(completedFormEpstein (planarForm τ) s - completedFormEpstein (planarForm ρ) s).re
  = ∫ t in Ioi 1, (planarTheta τ t - planarTheta ρ t) * (t ^ s + t ^ (1 - s)) / t.
```
By `§2.3`, the integrand is continuous, nonnegative everywhere on `(1, ∞)`, and strictly positive everywhere on `(1, ∞)` whenever `τ ∉ SL(2, ℤ) · ρ`. Since `π^s / Real.Gamma s > 0` for every real `s > 0`, dividing by `π^(-s) * Real.Gamma s` yields `(formEpstein (planarForm ρ) s).re ≤ (formEpstein (planarForm τ) s).re` for all `s > 0` with `s ≠ 1`, strictly when `τ ∉ SL(2, ℤ) · ρ`; for `s > 1` this identifies with `UpperHalfPlane.epsteinZeta` by `§0.3`.

Record also the sign flip on `(-1, 0)`: since `Real.Gamma s < 0` on `(-1, 0)` while the completed difference remains strictly positive, `ρ` is the unique global **maximizer** of `(formEpstein (planarForm τ) s).re` for every `s ∈ (-1, 0)`.

*Needs:* §§0.3, 2.3; Tau Ceti `UpperHalfPlane.epsteinZeta`; Mathlib `Real.Gamma_pos_of_pos`, `MeasureTheory.integral_pos_of_integrable_nonneg_nonzero`.

**Checks.**
- At `s = 0`, `formEpstein (planarForm τ) 0 = -1` for every `τ ∈ ℍ`, so strict uniqueness fails at `s = 0`.
- For `s ∈ (0, 1)` (e.g., `s = 1/2`), both `E_ρ(1/2) < 0` and `E_τ(1/2) < 0`, and still `E_ρ(1/2) ≤ E_τ(1/2)` (in fact `E_ρ(1/2) = (√3/2)^{1/2} · 6 ζ(1/2) L(1/2, χ₋₃) ≈ -3.9210 < -3.9003 ≈ 4 ζ(1/2) L(1/2, χ₋₄) = E_i(1/2)`).
- For `s ∈ (-1, 0)`, `Real.Gamma s < 0` reverses the inequality: `E_τ(s) ≤ E_ρ(s)`, showing why `s > 0` cannot be relaxed to `s > -1`.
- At `s = 1`, `formEpstein` has a simple pole (normal-form junk value `0`), so `s ≠ 1` is required.

### 3.2 Unique hexagonal maximum of `(Im τ)⁶ |Δ(τ)|` and of the flat-torus Laplacian determinant (Osgood–Phillips–Sarnak)

Prove the **global maximum and strict uniqueness of the modular discriminant height** and the **Osgood–Phillips–Sarnak flat-torus theorem** (Osgood–Phillips–Sarnak 1988, §1):

- **Modular discriminant height maximum:** for every `τ ∈ ℍ`,
  ```text
  discriminantHeight τ ≤ discriminantHeight UpperHalfPlane.ρ,
  ```
  that is, `τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤ UpperHalfPlane.ρ.im ^ 6 * ‖ModularForm.discriminant UpperHalfPlane.ρ‖`, with equality if and only if `∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ`.
- **Logarithmic period and Dedekind eta form:** equivalently, for every `τ ∈ ℍ`, `UpperHalfPlane.logPeriod τ ≤ UpperHalfPlane.logPeriod UpperHalfPlane.ρ` and `τ.im * ‖ModularForm.eta τ‖ ^ 4 ≤ UpperHalfPlane.ρ.im * ‖ModularForm.eta UpperHalfPlane.ρ‖ ^ 4`, with equality if and only if `τ ∈ SL(2, ℤ) · ρ`.
- **Zeta-regularized determinant of the Laplacian on flat unit-area two-tori:** for every `τ ∈ ℍ`,
  ```text
  det'(Δ_{T_τ}) ≤ det'(Δ_{T_ρ}),
  ```
  with equality if and only if `τ ∈ SL(2, ℤ) · ρ` (equivalently `ζ_{T_ρ}'(0) ≤ ζ_{T_τ}'(0)`, with strict inequality off the hexagonal orbit).

Route: apply the exact Kronecker–Mellin integral identity of `§0.4` with `τ₁ = ρ` and `τ₂ = τ`:
```text
(1 / 6) * Real.log (discriminantHeight ρ / discriminantHeight τ)
  = UpperHalfPlane.logPeriod ρ - UpperHalfPlane.logPeriod τ
  = ∫ t in Ioi 1, (planarTheta τ t - planarTheta ρ t) * (1 + 1 / t).
```
By `§2.3`, the integrand is continuous, nonnegative on `(1, ∞)`, and strictly positive on `(1, ∞)` whenever `τ ∉ SL(2, ℤ) · ρ`. Hence `Real.log (discriminantHeight ρ / discriminantHeight τ) ≥ 0`, strictly when `τ ∉ SL(2, ℤ) · ρ`. Note that taking the limit `s → 1⁺` in `§3.1` alone yields the non-strict bound `discriminantHeight τ ≤ discriminantHeight ρ`; the integral representation is what delivers strict uniqueness of the maximizer. The flat-torus Laplacian determinant statement follows immediately from `det'(Δ_{T_τ}) = (discriminantHeight τ)^{1/6}` (`§0.4`).

*Needs:* §§0.4, 2.3; Tau Ceti `UpperHalfPlane.logPeriod`; Mathlib `ModularForm.discriminant`, `ModularForm.eta`, `MeasureTheory.integral_pos_of_integrable_nonneg_nonzero`.

**Checks.**
- At `τ = i`, `discriminantHeight i = |η(i)|²⁴ = Γ(1/4)²⁴ / (2²⁴ π¹⁸) ≈ 0.0017854`, whereas at `τ = ρ`, `discriminantHeight ρ = (√3/2)⁶ |η(ρ)|²⁴ = 3⁶ Γ(1/3)³⁶ / (2³⁰ π²⁴) ≈ 0.0020272 > 0.0017854`.
- At `τ = T • ρ`, equality holds, matching `SL(2, ℤ)`-invariance.
- As `Im τ → ∞`, `discriminantHeight τ → 0` and `det'(Δ_{T_τ}) → 0`, confirming that the extremum is a global **maximum** (and `-log det'(Δ_{T_τ}) = ζ_{T_τ}'(0)` is minimized at `ρ`).

## Layer 4: Universal optimality of `A₂` among planar lattices (Cohn–Kumar 2007, lattice case)

### 4.1 Lattice energy of completely monotonic potentials and Tonelli–Laplace representation

Develop the energy functional `latticeEnergy f A = ∑' x : {x : Fin n → ℤ // x ≠ 0}, f (A[x])` for completely monotonic potentials `f` on `(0, ∞)`:

- **Sufficient decay criterion:** prove for every positive rank `n ≥ 1`, every `A : PosDefForm n`, and every `f : ℝ → ℝ` with `∃ C δ : ℝ, 0 < δ ∧ ∀ r ≥ 1, |f r| ≤ C * r ^ (-(n / 2 + δ))` (or `f = O(r^{-(n/2 + δ)})` as `r → ∞`), that `x ↦ f (A[x])` is summable over `{x : Fin n → ℤ // x ≠ 0}` (by comparison with `formEpsteinSeries A (n/2 + δ)` of `§0.3`).
- **Tonelli–Laplace energy representation:** let `f : ℝ → ℝ` satisfy `TauCeti.IsCompletelyMonotoneOnIoi f`, and let `μ : Measure ℝ≥0` be its unique open-half-line Bernstein representing measure from `TauCeti.hausdorff_bernstein_widder_onIoi` (`RepresentsLaplaceOnIoi μ f`). Prove for every `n ≥ 1` and every `A : PosDefForm n`:
  1. As extended nonnegative reals,
     ```text
     ∑' x : {x : Fin n → ℤ // x ≠ 0}, ENNReal.ofReal (f (A[x]))
       = ∫⁻ u : ℝ≥0, (∑' x : {x : Fin n → ℤ // x ≠ 0}, ENNReal.ofReal (Real.exp (-A[x] * (u : ℝ)))) ∂μ.
     ```
  2. If `x ↦ f (A[x])` is summable over `{x ≠ 0}`, then `μ {0} = 0`, the function `u ↦ formTheta A ((u : ℝ) / π) - 1` is `μ`-integrable on `Ioi (0 : ℝ≥0)`, and
     ```text
     latticeEnergy f A = ∫ u in Ioi (0 : ℝ≥0), (formTheta A ((u : ℝ) / π) - 1) ∂μ.
     ```
  3. Moreover, if `f` is not identically zero on `(0, ∞)` and `x ↦ f (A[x])` is summable, then `0 < μ (Ioi (0 : ℝ≥0))`.

Route: complete monotonicity gives `f(r) ≥ 0` on `(0, ∞)`, and `A[x] > 0` for `x ≠ 0`. Apply Tonelli's theorem (`MeasureTheory.lintegral_tsum`) to the countable family of nonnegative measurable functions `u ↦ ENNReal.ofReal (exp(-A[x] * u))` against `μ`. Finiteness of the left-hand side forces `μ {0} = 0` because at `u = 0` the inner sum is `∑_{x ≠ 0} 1 = ∞`, and converts the extended-real integral into the Bochner integral on `Ioi 0`.

*Needs:* §§0.1, 0.3; Tau Ceti `TauCeti.IsCompletelyMonotoneOnIoi`, `TauCeti.RepresentsLaplaceOnIoi`, `TauCeti.hausdorff_bernstein_widder_onIoi`, `TauCeti.RepresentsLaplaceOnIoi.sigmaFinite`; Mathlib `MeasureTheory.lintegral_tsum`, `ENNReal.ofReal_tsum_of_nonneg`.

**Checks.**
- For the Gaussian `f(r) = exp(-π t r)` (`t > 0`), `μ = δ_{π t}` has `μ {0} = 0`, and the integral formula recovers `latticeEnergy f A = formTheta A t - 1`.
- For the Riesz potential `f(r) = r^(-s)` (`s > n/2`), `dμ(u) = (u^(s - 1) / Γ(s)) du` is an infinite measure (`RepresentsLaplaceOnIoi`, NOT a finite measure), `μ {0} = 0`, and the formula recovers the Mellin representation `formEpsteinSeries A s = Γ(s)⁻¹ ∫₀^∞ (Θ_A(u/π) - 1) u^(s-1) du`.
- For the constant `f(r) = 1`, `μ = δ_0` has `μ {0} = 1 > 0` and the energy diverges (`∑ 1 = ∞`); for `f(r) = 1/r` in rank `2`, `μ` is Lebesgue measure and `E_τ(1) = ∞`, so the summability hypothesis genuinely excludes both.

### 4.2 Universal optimality and uniqueness of the hexagonal lattice among covolume-one planar lattices

Prove **universal optimality of `A₂` among planar lattices** (Cohn–Kumar 2007, §1 & Proposition 1.1; Montgomery 1988):

- **Sharp summability-transfer form:** let `f : ℝ → ℝ` satisfy `TauCeti.IsCompletelyMonotoneOnIoi f`, and let `τ ∈ ℍ`. If `p ↦ f ((planarForm τ)[p])` is summable over `{p : ℤ × ℤ // p ≠ 0}`, then `p ↦ f ((planarForm ρ)[p])` is also summable and
  ```text
  planarEnergy f UpperHalfPlane.ρ ≤ planarEnergy f τ.
  ```
  If in addition `∃ r > 0, 0 < f r` (i.e., `f` is not identically zero on `(0, ∞)`), then equality holds if and only if `∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ`.
- **Decay-criterion form:** for every `f : ℝ → ℝ` satisfying `TauCeti.IsCompletelyMonotoneOnIoi f` and `∃ C δ : ℝ, 0 < δ ∧ ∀ r ≥ 1, f r ≤ C * r ^ (-(1 + δ))`, `planarEnergy f τ` converges for every `τ ∈ ℍ` and is globally minimized at `ρ` (uniquely modulo `SL(2, ℤ)` whenever `∃ r > 0, 0 < f r`).
- **Standard potential corollaries:** record explicitly the inverse-power potentials `f(r) = r^(-s)` (`s > 1`, recovering `§3.1` on `s > 1`), inverse multiquadric potentials `f(r) = (c² + r)^(-β)` (`c > 0`, `β > 1`), and Gaussian mixtures `f(r) = ∑_j w_j exp(-α_j r)` (`w_j, α_j > 0`).

Route: apply `§4.1` to the representing measure `μ` of `f` (`μ {0} = 0`). By `§2.3`, `planarTheta ρ (u / π) - 1 ≤ planarTheta τ (u / π) - 1` for every `u > 0`, with strict inequality for every `u > 0` whenever `τ ∉ SL(2, ℤ) · ρ`. Monotonicity of `∫⁻ · ∂μ` immediately yields summability at `ρ` and the non-strict inequality; when `f` is not identically zero on `(0, ∞)`, `μ (Ioi 0) > 0` (`§4.1`), so integrating the strictly positive difference `planarTheta τ (u/π) - planarTheta ρ (u/π)` over `Ioi 0` yields strict inequality.

*Needs:* §§2.3, 4.1; Tau Ceti `TauCeti.IsCompletelyMonotoneOnIoi`.

**Checks.**
- For `f ≡ 0` (completely monotonic), `planarEnergy 0 τ = 0` for all `τ`, so the non-vanishing hypothesis `∃ r > 0, 0 < f r` is necessary for uniqueness.
- For `f(r) = (1 + r)^(-2)` (inverse multiquadric, `β = 2 > 1`), `f` is completely monotonic on `(0, ∞)` with `f(r) ≤ r^(-2)` and `f(1) = 1/4 > 0`, so `ρ` is the unique global minimizer modulo `SL(2, ℤ)`.
- Replacing completely monotonic by merely decreasing and convex is insufficient: a compactly supported potential `f(r) = max(1 - r / R, 0)²` with `1 < R < 2/√3` vanishes identically on `Λ_ρ ∖ {0}` (minimum `2/√3`) and on `Λ_i ∖ {0}` (minimum `1`), whereas a slightly larger `R ∈ (2/√3, √2)` is positive on `Λ_ρ` and zero on rectangular lattices of larger second shell — complete monotonicity (not mere convexity) is essential.

## Layer 5: Higher-dimensional local extremality and spherical design lattices (Coulangeon, Sarnak–Strömbergsson, Coulangeon–Schürmann)

### 5.1 Exponential curves on `SL_n(ℝ)/SO(n)` and first and second variations of `Θ_A(t)` and `E_A(s)`

Develop the intrinsic differential calculus on `unitDetForms n` (`n ≥ 1`):

- **Geodesic / exponential curves:** for `A ∈ unitDetForms n` and a symmetric matrix `H : Matrix (Fin n) (Fin n) ℝ` (`Hᵀ = H`) satisfying the tangency condition `Matrix.trace (A.val⁻¹ * H) = 0`, define the symmetric positive square root `A^{1/2}` (from spectral decomposition of symmetric positive definite matrices in Mathlib), the traceless symmetric matrix `X := A^{-1/2} H A^{-1/2}` (`Xᵀ = X`, `tr X = 0`), and the smooth curve
  ```text
  expCurve A H u := A * NormedSpace.exp (u • (A⁻¹ * H)) = A^{1/2} * NormedSpace.exp (u • X) * A^{1/2}
  ```
  Prove that `expCurve A H u ∈ unitDetForms n` for every `u ∈ ℝ` (symmetry, positive definiteness, and `det (expCurve A H u) = det A * exp (u * tr X) = 1`), that `u ↦ expCurve A H u` is `C^∞` with Taylor expansion
  ```text
  expCurve A H u = A + u • H + (u² / 2) • (H * A⁻¹ * H) + O(u³),
  ```
  and that `X ↦ A^{1/2} * exp X * A^{1/2}` restricts to a local diffeomorphism from `{X ∈ Sym_n(ℝ) | tr X = 0}` onto an open neighborhood of `A` in `unitDetForms n` (so a strictly positive-definite second variation on the tangent space implies `∀ᶠ B in 𝓝[unitDetForms n \ {A}] A, F A < F B`).
- **First and second variations of `formTheta`:** for `A ∈ unitDetForms n`, `t > 0`, and tangent `H` (`Hᵀ = H`, `tr(A⁻¹ H) = 0`), prove that `u ↦ formTheta (expCurve A H u) t` is `C²` near `0` with
  ```text
  d/du|_{u=0} formTheta (expCurve A H u) t
    = -π * t * ∑' x : Fin n → ℤ, H[x] * exp(-π * t * A[x]),
  d²/du²|_{u=0} formTheta (expCurve A H u) t
    = ∑' x : Fin n → ℤ, (-π * t * (H * A⁻¹ * H)[x] + (π * t)^2 * H[x]^2) * exp(-π * t * A[x]).
  ```
- **First and second variations of `formEpsteinSeries`:** for `A ∈ unitDetForms n`, real `s > n/2`, and tangent `H`, prove that `u ↦ (formEpsteinSeries (expCurve A H u) s).re` is `C²` near `0` with
  ```text
  d/du|_{u=0} E_{expCurve A H u}(s)
    = -s * ∑' x ≠ 0, H[x] * A[x]^(-s - 1),
  d²/du²|_{u=0} E_{expCurve A H u}(s)
    = ∑' x ≠ 0, (-s * (H * A⁻¹ * H)[x] * A[x]^(-s - 1) + s * (s + 1) * H[x]^2 * A[x]^(-s - 2)).
  ```

*Needs:* §§0.1, 0.3; LatticePackingsAndPerfectForms §0.1; Mathlib `Matrix.IsHermitian.spectral_theorem`, `NormedSpace.exp`, `Matrix.trace`, `HasDerivAt`, `fderiv`.

**Checks.**
- For `A = I₂` and `H = diag(1, -1)` (`tr H = 0`), `expCurve I₂ H u = diag(e^u, e^{-u})`, which has determinant `1`, derivative `diag(1, -1)` at `0`, and second derivative `diag(1, 1) = H I₂⁻¹ H` at `0`.
- For `H = I₂` (`tr H = 2 ≠ 0`), `det (exp(u I₂)) = e^{2u} ≠ 1`, confirming why `tr(A⁻¹ H) = 0` is required to stay in `unitDetForms n`.
- Integrating the `formTheta` first and second variations against `t^{s-1} dt` over `(0, ∞)` recovers the `formEpsteinSeries` first and second variations multiplied by `π^{-s} Γ(s)`.

### 5.2 All-shells `2`-designs as critical points and strongly perfect lattices at large `t` and `s`

Define `IsAllShellsDesign t A` as in the Conventions and prove the first-variation and asymptotic second-variation theorems (Coulangeon 2006, Propositions 2.1, 2.2 & Theorem 3.1; Coulangeon–Schürmann 2012, Proposition 2.2 & Theorem 3.1):

- **Shell-moment quadratic and quartic identities:** for any positive-rank `A : PosDefForm n`, `m > 0`, and symmetric `H` with `X = A^{-1/2} H A^{-1/2}`:
  1. If `shell A m` is a spherical `2`-design in `FormSpace A`, then `∑_{x ∈ shell A m} H[x] = (m / n) * #(shell A m) * tr(A⁻¹ H)` and `∑_{x ∈ shell A m} (H A⁻¹ H)[x] = (m / n) * #(shell A m) * tr((A⁻¹ H)²)`.
  2. If `shell A m` is a spherical `4`-design in `FormSpace A` and `tr(A⁻¹ H) = 0`, then
     ```text
     ∑_{x ∈ shell A m} H[x]^2 = (2 * m^2 / (n * (n + 2))) * #(shell A m) * tr((A⁻¹ H)^2).
     ```
- **Critical-point theorem (all-shells `2`-designs):** if `A ∈ unitDetForms n` (`n ≥ 1`) satisfies `IsAllShellsDesign 2 A`, then `d/du|_{u=0} formTheta (expCurve A H u) t = 0` for every `t > 0` and `d/du|_{u=0} E_{expCurve A H u}(s) = 0` for every `s > n/2`, for every tangent `H` (`Hᵀ = H`, `tr(A⁻¹ H) = 0`). Record the automorphism-group criterion: if `Aut(A)` acts irreducibly on `ℝⁿ` (`LatticePackingsAndPerfectForms §4.4`), then every nonempty shell of `A` is a `2`-design (`IsAllShellsDesign 2 A`).
- **Asymptotic local minimality of strongly perfect lattices (Coulangeon 2006, Theorem 3.1):** if `A ∈ unitDetForms n` (`n ≥ 1`) satisfies `IsAllShellsDesign 2 A` and `IsStronglyPerfect A` (its minimal shell `S(A)` is a spherical `4`-design, `LatticePackingsAndPerfectForms §5.3`), then there exist thresholds `t₀ > 0` and `s₀ > n/2` (depending on `A`) such that `A` is a strict local minimum of `formTheta · t` on `unitDetForms n` for every `t ≥ t₀` and of `E_·(s)` on `unitDetForms n` for every `s ≥ s₀`. Route: in the second variation of `§5.1`, the minimal shell `m = A.min` contributes `(#S(A) / (n(n+2))) * tr((A⁻¹ H)²) * π t m * (2π t m - (n+2)) * exp(-π t m)` (resp. `(#S(A) / (n(n+2))) * tr((A⁻¹ H)²) * s(2s - n) * m^(-s)`), which is strictly positive and dominates all higher shells `m' > A.min` as `t → ∞` (resp. `s → ∞`).

*Needs:* §5.1; LatticePackingsAndPerfectForms §§4.4, 5.1–5.3.

**Checks.**
- For `n = 2`, `A = I₂`, `H = diag(1, -1)` (`tr H = 0`, `tr(H²) = 2`), the `4`-design formula would predict `∑_{x ∈ S(I₂)} H[x]² = 2·1²/(2·4) · 4 · 2 = 2`, whereas the actual sum over `{±e₁, ±e₂}` is `1 + 1 + 1 + 1 = 4` (for `H = [[0,1],[1,0]]` the sum is `0 ≠ 2`), confirming that `I₂` is an all-shells `2`-design (critical point) but not a `4`-design (and indeed a saddle point by `§1.2`).
- For `n = 2`, `A = planarForm ρ`, `m = 2/√3`, `#S(A) = 6`, every traceless symmetric `H` satisfies `∑_{x ∈ S(A)} H[x]² = (2 m² / 8) · 6 · tr((A⁻¹ H)²) = 2 tr((A⁻¹ H)²)`, matching `5.2`'s formula exactly.
- Minimal-shell strong eutaxy alone (without `IsAllShellsDesign 2 A`) does not force the higher-shell first-variation terms to vanish at finite `t`.

### 5.3 All-shells `4`-designs: exact Epstein Hessian for all `s > n/2` and self-dual theta Hessian positivity

Prove the exact all-parameter Hessian formulas for all-shells `4`-design lattices (Coulangeon 2006, Theorem 3.3; Sarnak–Strömbergsson 2006, Theorem 2; Coulangeon–Schürmann 2012, Proposition 3.2 & Theorem 3.3):

- **Exact Epstein Hessian for all `s > n/2`:** if `A ∈ unitDetForms n` (`n ≥ 1`) satisfies `IsAllShellsDesign 4 A`, then for every real `s > n/2` and every tangent `H` (`Hᵀ = H`, `tr(A⁻¹ H) = 0`),
  ```text
  d²/du²|_{u=0} E_{expCurve A H u}(s) = (s * (2 * s - n) / (n * (n + 2))) * E_A(s) * Matrix.trace ((A.val⁻¹ * H) ^ 2).
  ```
  Since `s > n/2 > 0`, `E_A(s) > 0`, and `tr((A⁻¹ H)²) > 0` for `H ≠ 0`, conclude that **every all-shells `4`-design form `A ∈ unitDetForms n` is a strict local minimum of `E_·(s)` on `unitDetForms n` for every `s > n/2`**.
- **Exact theta Hessian differential identity and duality:** if `A ∈ unitDetForms n` (`n ≥ 1`) satisfies `IsAllShellsDesign 4 A`, define the scalar Hessian coefficient
  ```text
  thetaHessCoeff A t := (1 / n) * t * deriv (formTheta A) t + (2 / (n * (n + 2))) * t ^ 2 * iteratedDeriv 2 (formTheta A) t
                      = ∑' x : Fin n → ℤ, (π * t * A[x] / (n * (n + 2))) * (2 * π * t * A[x] - (n + 2)) * exp(-π * t * A[x]).
  ```
  Prove for every `t > 0` and every tangent `H` that
  ```text
  d²/du²|_{u=0} formTheta (expCurve A H u) t = thetaHessCoeff A t * Matrix.trace ((A.val⁻¹ * H) ^ 2),
  ```
  and by differentiating the Poisson inversion law `§0.2` twice along `expCurve A H u`, prove the **Hessian duality law**:
  ```text
  thetaHessCoeff A t = t ^ (-(n : ℝ) / 2) * thetaHessCoeff A⁻¹ (1 / t).
  ```
- **Sufficient criterion for all-temperature local minimality (Coulangeon–Schürmann 2012, Theorem 3.3):** if `A ∈ unitDetForms n` (`n ≥ 1`) satisfies `IsAllShellsDesign 4 A`, is **isodual** (`∃ U : GL (Fin n) ℤ, actGL U A = A⁻¹`), and satisfies `thetaHessCoeff A t > 0` for all `t ≥ 1`, then `thetaHessCoeff A t > 0` for all `t > 0`, so `A` is a **strict local minimum of `formTheta · t` on `unitDetForms n` for every `t > 0`**. In particular, if `2 * π * A.min > n + 2`, then every nonzero shell summand of `thetaHessCoeff A t` is strictly positive for every `t ≥ 1`, giving `thetaHessCoeff A t > 0` for all `t > 0` automatically.
- **Local universal optimality transfer:** if `A ∈ unitDetForms n` (`n ≥ 1`) is an all-shells `2`-design whose theta Hessian coefficient `thetaHessCoeff A t > 0` for all `t > 0` (with uniform local Hessian positivity), then for every completely monotonic potential `f` on `(0, ∞)` (`TauCeti.IsCompletelyMonotoneOnIoi f`) that is not identically zero on `(0, ∞)` and satisfies the decay criterion `f(r) = O(r^{-(n/2 + δ)})` (`δ > 0`), `A` is a **strict local minimum of `latticeEnergy f` on `unitDetForms n`** (by differentiating the Tonelli–Laplace representation of `§4.1` under the integral sign).

*Needs:* §§0.2, 4.1, 5.1, 5.2; LatticePackingsAndPerfectForms §1.1.

**Checks.**
- For `s > n/2`, the factor `s (2s - n) / (n(n + 2))` is strictly positive, vanishing at `s = n/2` (where `E_A(s)` has its simple pole).
- At `n = 2`, `A = planarForm ρ`, `A.min = 2/√3`: `2π A.min = 4π/√3 ≈ 7.255 > 4 = n + 2`, so every nonzero term of `thetaHessCoeff A t` is positive for `t ≥ 1`.
- At `n = 24`, `A = Λ₂₄`, `A.min = 4`: `2π A.min = 8π ≈ 25.133 < 26 = n + 2`, so the single-shell threshold `2π A.min > n + 2` is **not** met at `t = 1` for `Λ₂₄`, and `§5.4` genuinely needs the two-shell estimate combining `#S₄ = 196560` and `#S₆ = 16773120`.

### 5.4 Local universal optimality of `A₂`, `D₄`, `E₈`, and the Leech lattice `Λ₂₄`

Apply `§5.3` to the four classical strongly perfect lattices (via Tau Ceti's `typeARootLattice 2`, `checkerboardLattice 4`, `typeE₈RootLattice`, and `leechLattice`, normalized to `unitDetForms n` through `unitDetNormalize (gramForm hL b)`):

- **All-shells `4`-design and isoduality verification:**
  1. **`A₂` (`n = 2`):** `Aut(A₂) ≅ D₆` forces every nonempty shell to be a union of regular hexagons (spherical `5`-designs), and `unitDetNormalize (gramForm A₂)` is congruent to `planarForm ρ`, hence isodual with `min = 2/√3` (`2π · 2/√3 = 4π/√3 > 4 = 2 + 2`).
  2. **`D₄` (`n = 4`):** `Aut(D₄) ≅ W(F₄)` (generated by coordinate permutations, sign changes, and the Hadamard orthogonal involution `(1/2)[[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]`) admits no non-radial homogeneous invariant polynomial of degree `2` or `4` (verified directly on `p₄(2,0,0,0) = 16 ≠ 4 = p₄(1,1,1,1)`), so every nonempty shell of `D₄` is a spherical `5`-design; the similarity of ratio `1/√2` `(x₀, x₁, x₂, x₃) ↦ ((x₀+x₁)/2, (x₀-x₁)/2, (x₂+x₃)/2, (x₂-x₃)/2)` carries `D₄` onto `D₄^∨`, so `D₄^∨` is isometric to `D₄` rescaled by `1/√2`, proving isoduality of `unitDetNormalize (gramForm D₄)` with `min = √2` (`2π √2 ≈ 8.886 > 6 = 4 + 2`).
  3. **`E₈` (`n = 8`):** Venkov's theorem (`LatticePackingsAndPerfectForms §5.7`) proves every nonempty shell of `E₈` is a spherical `7`-design; unimodularity (`det = 1`) makes `gramForm E₈` self-dual (`actGL (A⁻¹) A = A⁻¹`), with `min = 2` (`2π · 2 = 4π ≈ 12.566 > 10 = 8 + 2`).
  4. **`Λ₂₄` (`n = 24`):** Venkov's theorem (`LatticePackingsAndPerfectForms §5.7`) proves every nonempty shell of `Λ₂₄` is a spherical `11`-design; unimodularity makes `gramForm Λ₂₄` self-dual with `min = 4`. From `Θ_{Λ₂₄} = E₄³ - 720 Δ` (`ThetaSeries §8.4`), the first two nonempty shell cardinalities are `#S₄(Λ₂₄) = 196560` and `#S₆(Λ₂₄) = 16773120` (with `#S₂(Λ₂₄) = 0`). For `t ≥ 13 / (4π)` every nonzero shell term of `thetaHessCoeff Λ₂₄ t` is positive; for `1 ≤ t < 13 / (4π)`, the first two shells satisfy `196560 · 4π (8π t - 26) e^{-4π t} + 16773120 · 6π (12π t - 26) e^{-6π t} > 0` (since `16773120 / 196560 = 256/3` and `(3/2)(256/3) e^{-2π t} (12π t - 26) ≥ 128 e^{-13/2} (12π - 26) > 2.2 > 0.87 > 26 - 8π t`), while all shells `m ≥ 8` are strictly positive. Thus `thetaHessCoeff Λ₂₄ t > 0` for all `t ≥ 1`, hence for all `t > 0` by self-duality.
- **Headline theorem (Coulangeon–Schürmann 2012, Theorem 1.1 & Corollary 3.4; Sarnak–Strömbergsson 2006, Theorem 2):** each of the determinant-one forms of `A₂`, `D₄`, `E₈`, and `Λ₂₄` is a **strict local minimum** on `unitDetForms n` of:
  - `formTheta · t` for every `t > 0`,
  - `E_·(s)` for every real `s > n/2`, and
  - `latticeEnergy f` for every nonzero completely monotonic potential `f` on `(0, ∞)` satisfying `f(r) = O(r^{-(n/2 + δ)})` (`δ > 0`).

*Needs:* §5.3; LatticePackingsAndPerfectForms §§0.2, 1.2, 5.7; ThetaSeries §8.4; Tau Ceti `TauCeti.IntegralLattice.typeARootLattice`, `TauCeti.IntegralLattice.isPosDef_typeARootLattice`, `TauCeti.IntegralLattice.checkerboardLattice`, `TauCeti.IntegralLattice.isPosDef_checkerboardLattice`, `TauCeti.IntegralLattice.typeE₈RootLattice`, `TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice`, `TauCeti.leechLattice`, `TauCeti.isPosDef_leechLattice`, `TauCeti.IntegralLattice.gramForm`, `TauCeti.IntegralLattice.thetaSeries_realModel_leechLattice_eq_E₄_cube_sub_mul_discriminant`.

**Checks.**
- For `D₄`: `p₄(2, 0, 0, 0) = 16`, while `(1/2) H (2, 0, 0, 0) = (1, 1, 1, 1)` has `p₄(1, 1, 1, 1) = 4 ≠ 16`, confirming that no non-radial degree-`4` polynomial is `W(F₄)`-invariant.
- For `E₈ ⊕ E₈` (`n = 16`): `r = 2` in Venkov's theorem gives only `3`-designs (`LatticePackingsAndPerfectForms §5.7`), not `4`-designs, and `E₈ ⊕ E₈` is not even extreme for Hermite's invariant, so it is outside `§5.3–5.4`.
- For `Λ₂₄` at `t = 1`: `8π - 26 ≈ -0.8673` (shell `4` contribution `≈ -0.01197`) while `12π - 26 ≈ +11.699` (shell `6` contribution `≈ +0.03860`), giving a strictly positive sum `> +0.0266 > 0`.

## Worked examples

The following table collects concrete calibration values for unit-determinant forms `A ∈ unitDetForms n` across Layers 0–5:

| Lattice (`det = 1` normalized) | `n` | `min` (`= γ`) | First shells `#S_m` | Design strength (all shells) | `2π min` vs `n + 2` | Extremality status |
| --- | --- | --- | --- | --- | --- | --- |
| `ℤ²` (`τ = i`) | `2` | `1` | `#S₁ = 4`, `#S₂ = 4` | `3` (not `4`) | `2π ≈ 6.28 > 4` | Critical point; **nondegenerate saddle** for all `t > 0`, `s > 1` (§1.2) |
| `A₂` (`τ = ρ`) | `2` | `2/√3 ≈ 1.1547` | `#S_{2/√3} = 6`, `#S_{6/√3} = 6` | `5` | `4π/√3 ≈ 7.26 > 4` | **Unique global minimum** of `Θ_τ(t)`, `E_τ(s)` (`s > 0, s ≠ 1`), and all CM energies; **unique global maximum** of `(Im τ)⁶ |Δ(τ)|` and `det'(Δ)` (§§2.3, 3.1, 3.2, 4.2, 5.4) |
| `D₄` | `4` | `√2 ≈ 1.4142` | `#S_{√2} = 24`, `#S_{2√2} = 24` | `5` | `2π√2 ≈ 8.89 > 6` | **Strict local minimum** of `Θ_A(t)`, `E_A(s)` (`s > 2`), and all CM energies (§5.4) |
| `E₈` | `8` | `2` | `#S₂ = 240`, `#S₄ = 2160` | `7` | `4π ≈ 12.57 > 10` | **Strict local minimum** of `Θ_A(t)`, `E_A(s)` (`s > 4`), and all CM energies (§5.4) |
| `Λ₂₄` | `24` | `4` | `#S₄ = 196560`, `#S₆ = 16773120` | `11` | `8π ≈ 25.13 < 26` (needs two shells) | **Strict local minimum** of `Θ_A(t)`, `E_A(s)` (`s > 12`), and all CM energies (§5.4) |
| `diag(1/2, 2)` (`τ = 2i`) | `2` | `1/2` | `#S_{1/2} = 2`, `#S₂ = 2` | not `2`-design | — | Not critical; strictly beaten by `i` and `ρ` (§§1.1, 2.3) |

Explicit numerical benchmarks in rank `2`:
- Theta values at `t = 1`: `Θ_ρ(1) ≈ 1.15960 < 1.18034 ≈ Θ_i(1)`.
- Continued Epstein values at `s = 1/2`: `E_ρ(1/2) = (√3/2)^{1/2} · 6 ζ(1/2) L(1/2, χ₋₃) ≈ -3.9210 < -3.9003 ≈ 4 ζ(1/2) L(1/2, χ₋₄) = E_i(1/2)`; at `s = 0`: `E_τ(0) = -1` for every `τ ∈ ℍ`.
- Modular discriminant height: `discriminantHeight i = Γ(1/4)²⁴ / (2²⁴ π¹⁸) ≈ 0.0017854 < 0.0020272 ≈ 3⁶ Γ(1/3)³⁶ / (2³⁰ π²⁴) = discriminantHeight ρ`.
- Laplacian determinant on flat unit-area two-tori: `det'(Δ_{T_i}) = |η(i)|⁴ ≈ 0.3483 < 0.3558 ≈ (√3/2) |η(ρ)|⁴ = det'(Δ_{T_ρ})`.

## Downstream consumers

- **Non-lattice universal optimality in dimensions `8` and `24` (future roadmap):** Cohn–Kumar–Miller–Radchenko–Viazovska (2022) prove global universal optimality of `E₈` and `Λ₂₄` among *all* point configurations of fixed density (not only lattices) via radial Fourier interpolation; Layer 4's completely monotonic lattice energy framework and Layer 5's local universal optimality for `E₈` and `Λ₂₄` provide the lattice-side foundation and calibration.
- **Arakelov geometry and Faltings heights of elliptic curves:** the global maximum of `(Im τ)⁶ |Δ(τ)|` at `τ = ρ` (`§3.2`) gives the archimedean lower bound on the stable Faltings height `h_F(E) ≥ -(1/2) log(2π) - (1/12) log((Im ρ)⁶ |Δ(ρ)|)` (Deligne's minimum at `j = 0`).
- **Spectral geometry of flat tori and Riemann surfaces:** `§0.4` and `§3.2` supply the flat-torus case of the Osgood–Phillips–Sarnak extremal determinant program.
- **Crystallization and lattice-sum asymptotics:** Layers 0–4 provide reusable Mellin, Poisson, and Bernstein–Widder tools for Madelung constants, Wigner crystals, and Riesz energy minimization.

## Scope and ownership

### Owned here

- Unit-determinant normalization `unitDetForms n`, `unitDetNormalize`, the real-parameter lattice theta function `formTheta A t`, the planar form bijection `planarForm : ℍ ≃ₜ unitDetForms 2`, and the general-rank theta inversion law `formTheta A t = (det A)^{-1/2} t^{-n/2} formTheta A⁻¹ (1/t)` (Layer 0, §§0.1–0.2).
- The general-rank Epstein zeta function `formEpstein A` of `PosDefForm n`, its Mellin transform, Riemann's split-Mellin meromorphic continuation, residue at `s = n/2`, functional equation, value and derivative at `s = 0`, and the Kronecker–Mellin integral identity for `discriminantHeight τ` and `det'(Δ_{T_τ})` (Layer 0, §§0.3–0.4).
- `SL(2, ℤ)` half-fundamental-domain reduction, cusp coercivity, orbifold critical and Hessian symmetry at `i` and `ρ`, the square-lattice saddle point theorem, and the 1D shifted-theta comparison estimates for Montgomery's proof (Layer 1).
- Montgomery's horizontal and vertical monotonicity theorems and global unique hexagonal minimization of `planarTheta τ t` (Layer 2).
- The Rankin–Cassels–Ennola–Diananda theorem for all `s > 1` and all continued `s > 0` (`s ≠ 1`), and the unique hexagonal maximization of `(Im τ)⁶ |Δ(τ)|` and `det'(Δ_{T_τ})` (Layer 3).
- Lattice energies of completely monotonic potentials via the open-half-line Hausdorff–Bernstein–Widder theorem, Tonelli's identity, and universal optimality (with uniqueness) of `A₂` among covolume-one planar lattices (Layer 4).
- Exponential curves and first/second variations of `formTheta` and `formEpstein` on `SL_n(ℝ)/SO(n)`, all-shells spherical `t`-designs, critical-point and Hessian theorems for all-shells `2`- and `4`-designs, self-dual theta Hessian positivity, and local universal optimality of `A₂`, `D₄`, `E₈`, and `Λ₂₄` (Layer 5).

### Consumed, not redefined

- **From [LatticePackingsAndPerfectForms](../LatticePackingsAndPerfectForms/README.md):** `PosDefForm`, `actGL`, `smulPos`, `Similar`, `gramForm`, `FormSpace A`, `stdLattice A`, dual form `A⁻¹` (`§§0.1–0.3, 0.5`), `min A` and finiteness of bounded-norm sets (`§1.1`), `Aut(A)` and irreducibility (`§4.4`), spherical `t`-designs and the moment criterion (`§§5.1–5.2`), `IsDesignForm` and `IsStronglyPerfect` (`§5.3`), and Venkov's shell-design theorem (`§5.7`).
- **From [ThetaSeries](../ThetaSeries/README.md):** lattice Poisson summation (`§1.1`), Gaussian Fourier transforms (`§1.6`), dual lattices and covolumes (`§§2.1, 2.3`), scalar theta series (`§3.1`), and the Leech theta identity `Θ_{Λ₂₄} = E₄³ - 720 Δ` (`§8.4`).
- **From [SpecialFunctionsTheta](../SpecialFunctionsTheta/README.md):** Jacobi's triple product (`§4.1`) and logarithmic derivatives of Jacobi theta functions (`§5.1`).
- **From Tau Ceti at the pin:** `TauCeti.PosDefForm` and `TauCeti.IntegralLattice.gramForm`, `UpperHalfPlane.epsteinZeta`, `UpperHalfPlane.logPeriod`, `UpperHalfPlane.tendsto_epsteinZeta_sub` (Kronecker's first limit formula), `TauCeti.ModularForm.eta_smul`, `ZLattice.thetaSeries`, `SchwartzMap.tsum_eq_tsum_dual_fourier`, `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul`, `TauCeti.meromorphicContinuation`, `TauCeti.IsCompletelyMonotoneOnIoi`, `TauCeti.RepresentsLaplaceOnIoi`, `TauCeti.hausdorff_bernstein_widder_onIoi`, and the root and Leech lattices `typeARootLattice`, `checkerboardLattice`, `typeE₈RootLattice`, and `leechLattice`.

### Not owned here

- **Non-lattice universal optimality in dimensions `8` and `24` (Cohn–Kumar–Miller–Radchenko–Viazovska 2022):** global energy minimization over arbitrary point configurations in `ℝ⁸` and `ℝ²⁴` via radial Fourier interpolation and modular-form magic functions is a separate future roadmap and is not a target here.
- **Non-lattice sphere packing bounds and Hermite constants `γ_n`:** owned by [LatticePackingsAndPerfectForms](../LatticePackingsAndPerfectForms/README.md).
- **Zero-location theory of Epstein zeta functions** (off-line zeros of `E_Q(s)` for class number `h ≥ 2`, Davenport–Heilbronn, and certified zero boxes): separate analytic number theory scope.
- **Global minimization of `E_A(s)` in dimension `n ≥ 3`:** Sarnak–Strömbergsson (2006) show that in dimension `3` the global minimizer switches between `A₃` (fcc) and `A₃*` (bcc) as `s` varies, and global optimality among lattices in dimensions `4, 8, 24` remains open in general; Layer 5 owns the proved **local** extremality theory in higher dimensions.
- **Determinants of Laplacians on higher-genus hyperbolic surfaces or curved metrics:** owned by spectral-geometry roadmaps; `§0.4` and `§3.2` treat only flat unit-area two-tori.
- **Faltings heights and Arakelov intersection theory:** owned by [ArakelovGeometryAndAbelianHeights](../ArakelovGeometryAndAbelianHeights/README.md).
- **The Epstein zeta function of a binary form as a partial zeta function of an imaginary quadratic field:** the comparison with ideal classes is owned by [EffectiveClassNumbers](../EffectiveClassNumbers/README.md) (its partial-zeta/Epstein comparison); this roadmap owns only the analytic theory of `formEpstein` on `PosDefForm n`.

## Exact supplier contracts

### From [LatticePackingsAndPerfectForms](../LatticePackingsAndPerfectForms/README.md)

| Sections | Supplied material | Consumed by |
| --- | --- | --- |
| `§§0.1, 0.2, 0.3, 0.5` | `PosDefForm n`, `actGL`, `smulPos`, `Similar`, `gramForm`, `FormSpace A`, `stdLattice A`, `covolume_stdLattice`, dual form `A⁻¹` and dual-lattice isometry | `0.1`, `0.2`, `5.1`, `5.4` |
| `§§1.1, 1.2` | `min A`, finiteness of bounded-norm sets `{x ∈ ℤⁿ | A[x] ≤ C}`, identification with `IntegralLattice.minimum` | `0.2`, `5.3`, `5.4` |
| `§4.4` | `Aut(A)` and irreducibility criterion for strong eutaxy | `5.2` |
| `§§5.1, 5.2, 5.3` | `IsSphericalDesign`, moment criterion `isSphericalDesign_iff_moments`, `IsDesignForm`, `IsStronglyPerfect` | `5.2` |
| `§5.7` | Venkov's theorem: every nonempty shell of `E₈` is a `7`-design and every nonempty shell of `Λ₂₄` is an `11`-design | `5.4` |

### From [ThetaSeries](../ThetaSeries/README.md)

| Sections | Supplied material | Consumed by |
| --- | --- | --- |
| `§§1.1, 1.6` | Lattice Poisson summation `SchwartzMap.tsum_eq_tsum_dual_fourier` and Gaussian Fourier transform `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul` | `0.2` |
| `§§2.1, 2.3` | `ZLattice.dual`, `ZLattice.covolume_dual` | `0.1`, `0.2` |
| `§3.1` | `ZLattice.thetaSeries` and its convergence | `0.1` |
| `§8.4` | `Θ_{Λ₂₄} = E₄³ - 720 Δ` (`thetaSeries_realModel_leechLattice_eq_E₄_cube_sub_mul_discriminant`) | `5.4` |

### From [SpecialFunctionsTheta](../SpecialFunctionsTheta/README.md)

| Sections | Supplied material | Consumed by |
| --- | --- | --- |
| `§4.1` | Jacobi's triple product for `θ₃` | `1.3` |
| `§5.1` | Logarithmic derivative series of `θ₃` (cosine-product derivative) | `1.3` |

### From Tau Ceti

| Declarations | Module | Consumed by |
| --- | --- | --- |
| `TauCeti.PosDefForm`, `eval`, `pairing`, `actGL`, `smulPos`, `Similar` | `TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Basic` | `0.1`, `5.1`–`5.4` |
| `TauCeti.IntegralLattice.gramForm`, `gramForm_eq_actGL` | `TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Gram` | `5.4` |
| `UpperHalfPlane.epsteinZeta`, `hasSum_epsteinZeta`, `logPeriod`, `logPeriod_smul`, `tendsto_epsteinZeta_sub`, `tendsto_sub_one_mul_epsteinZeta` | `TauCeti.NumberTheory.ModularForms.DedekindEta.LimitFormula` | `0.3`, `0.4`, `3.1`, `3.2` |
| `TauCeti.ModularForm.eta_smul`, `etaMultiplier` | `TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation` | `0.4` |
| `ZLattice.thetaSeries`, `summable_thetaSeries` | `TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic` | `0.1` |
| `ZLattice.summable_exp_neg_mul_norm_add_sq`, `ZLattice.covolume_dual` | `TauCeti.Algebra.Module.ZLattice.{Summable,Covolume}` | `0.1`, `0.2` |
| `SchwartzMap.tsum_eq_tsum_dual_fourier` | `TauCeti.Analysis.Fourier.Poisson.Lattice` | `0.2` |
| `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul` | `TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform` | `0.2` |
| `TauCeti.meromorphicContinuation`, `meromorphicNFOn_meromorphicContinuation`, `meromorphicContinuation_eqOn` | `TauCeti.Analysis.Meromorphic.Continuation` | `0.3` |
| `TauCeti.IsCompletelyMonotoneOnIoi`, `RepresentsLaplaceOnIoi`, `hausdorff_bernstein_widder_onIoi`, `RepresentsLaplaceOnIoi.sigmaFinite` | `TauCeti.Analysis.CompletelyMonotone.{Basic,Laplace.Representation,Bernstein.OpenHalfLine}` | `4.1`, `4.2`, `5.3` |
| `TauCeti.IntegralLattice.typeARootLattice`, `checkerboardLattice`, `typeE₈RootLattice`, `TauCeti.leechLattice`, their `isPosDef_*` theorems, and `thetaSeries_realModel_leechLattice_eq_E₄_cube_sub_mul_discriminant` | `TauCeti.LinearAlgebra.IntegralLattice.{RootLattice.TypeA.Basic,RootLattice.TypeD.Basic,RootLattice.TypeE.Basic,Rank24.Leech.Basic}`, `TauCeti.NumberTheory.ModularForms.ThetaSeries.Leech` | `5.4` |

### From Mathlib

| Declarations | Area | Consumed by |
| --- | --- | --- |
| `UpperHalfPlane`, `UpperHalfPlane.I`, `UpperHalfPlane.ρ`, `ModularGroup.S`, `ModularGroup.T`, `ModularGroup.fd`, `ModularGroup.exists_smul_mem_fd`, `ModularGroup.im_smul_eq_div_normSq`, `ModularGroup.three_le_four_mul_im_sq_of_mem_fd` | `Mathlib.Analysis.Complex.UpperHalfPlane`, `Mathlib.NumberTheory.Modular` | `0.1`, `1.1`, `1.2`, `2.1`–`2.3`, `3.1`, `3.2`, `4.2` |
| `ModularForm.eta`, `ModularForm.eta_ne_zero`, `ModularForm.discriminant` | `Mathlib.NumberTheory.ModularForms.{DedekindEta,Discriminant}` | `0.4`, `3.2` |
| `hasSum_mellin_pi_mul`, `WeakFEPair`, `ZLattice.summable_norm_rpow`, `Complex.Gamma`, `Real.Gamma_pos_of_pos`, `Real.hasDerivAt_Gamma_one` | `Mathlib.NumberTheory.LSeries`, `Mathlib.Algebra.Module.ZLattice`, `Mathlib.Analysis.SpecialFunctions.Gamma` | `0.3`, `0.4`, `3.1` |
| `Real.tsum_eq_tsum_fourier` | `Mathlib.Analysis.Fourier.PoissonSummation` | `1.2`, `1.3` |
| `MeasureTheory.lintegral_tsum`, `ENNReal.ofReal_tsum_of_nonneg`, `MeasureTheory.integral_pos_of_integrable_nonneg_nonzero` | `Mathlib.MeasureTheory.Integral` | `3.1`, `3.2`, `4.1`, `4.2` |
| `Matrix.PosDef`, `Matrix.PosDef.det_pos`, `Matrix.PosDef.inv`, `Matrix.IsHermitian.spectral_theorem`, `NormedSpace.exp`, `Matrix.trace`, `IsLocalMinOn`, `fderiv`, `HasDerivAt` | `Mathlib.LinearAlgebra.Matrix`, `Mathlib.Analysis.Matrix.Spectrum`, `Mathlib.Analysis.Normed.Algebra.Exponential`, `Mathlib.Topology.Order.LocalExtr`, `Mathlib.Analysis.Calculus` | `0.1`, `0.2`, `1.2`, `5.1`–`5.4` |

## References

- R. A. Rankin, *A minimum problem for the Epstein zeta-function*, Proc. Glasgow Math. Assoc. **1** (1953), 149–158.
- J. W. S. Cassels, *On a problem of Rankin about the Epstein zeta-function*, Proc. Glasgow Math. Assoc. **4** (1959), 73–80 (and addendum, ibid. **6** (1963), 116).
- V. Ennola, *A lemma about the Epstein zeta-function*, Proc. Glasgow Math. Assoc. **6** (1964), 198–201.
- P. H. Diananda, *Notes on two lemmas concerning the Epstein zeta-function*, Proc. Glasgow Math. Assoc. **6** (1964), 202–204.
- H. L. Montgomery, *Minimal theta functions*, Glasgow Math. J. **30** (1988), 75–85. (Theorem 1: global hexagonal minimum with the equality case; Lemmas 1–2: the one-dimensional theta derivative quotient and its bounds; Lemma 4: horizontal monotonicity; Lemmas 5–7: the differential inequality and vertical monotonicity; p. 75: the Epstein zeta consequence for all real s.)
- B. Osgood, R. Phillips, and P. Sarnak, *Extremals of determinants of Laplacians*, J. Funct. Anal. **80** (1988), 148–211. (§1: flat-torus determinant of the Laplacian `(Im τ) |η(τ)|⁴` and its hexagonal maximum.)
- P. Sarnak and A. Strömbergsson, *Minima of Epstein's zeta function and heights of flat tori*, Invent. Math. **165** (2006), 115–151. (§4 and Theorem 2: Hessian of `E_A(s)` on `SL_n(ℝ)/SO(n)` for `4`-design lattices and height extremals in dimensions `4, 8, 24`.)
- R. Coulangeon, *Spherical designs and zeta functions of lattices*, Int. Math. Res. Not. (2006), Art. ID 49620, 16 pp. (arXiv:math/0611735; Propositions 2.1–2.2, Theorems 3.1 and 3.3: variations of `E_A(s)` for spherical `2`- and `4`-design lattices.)
- H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math. Soc. **20** (2007), 99–148. (§1 and Proposition 1.1: universal optimality for completely monotonic functions of squared distance via Bernstein's theorem.)
- R. Coulangeon and A. Schürmann, *Energy minimization, periodic sets and spherical designs*, Int. Math. Res. Not. (2012), no. 4, 829–848. (arXiv:1003.4898; Theorem 1.1, Proposition 3.2, Theorem 3.3, Corollary 3.4: theta Hessian positivity, self-dual transfer, and local universal optimality of `A₂`, `D₄`, `E₈`, and `Λ₂₄`.)
- H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, and M. Viazovska, *Universal optimality of the `E₈` and Leech lattices and interpolation formulas*, Ann. of Math. **196** (2022), 983–1082. (Cited for scope boundary only: non-lattice global universal optimality via Fourier interpolation.)

### Prior formalization provenance

As a secondary formalization reference (non-prescriptive; this roadmap specifies the mathematics intrinsically and strengthens the results to full strict uniqueness, meromorphic continuation, completely monotonic energies, and higher-dimensional local extremality): the repository `morley-smith-formal` (`TauTrack/HexagonalMinimum/` and `TauTrack/Szpiro/Montgomery*.lean`, plus `TauTrack/EpsteinZeta/`) contains a Lean 4 formalization proving the non-strict inequalities `Θ_ρ(t) ≤ Θ_τ(t)` (for `t > 0`), `E(ρ, s) ≤ E(τ, s)` (for `s > 1`), and `(Im τ)⁶ |Δ(τ)| ≤ (Im ρ)⁶ |Δ(ρ)|` via a cusp estimate and a finite box-cover argument on the compact part of the fundamental domain, as well as the Mellin continuation and functional equation of lattice Epstein zeta functions in mixed spaces.
