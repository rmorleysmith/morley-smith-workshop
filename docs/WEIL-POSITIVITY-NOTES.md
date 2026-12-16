# Eta quotients and Weil's positivity criterion (noted 29 Nov 2026, for later)

Side discussion; nothing here is formalised yet. Return after more infrastructure, alongside Hecke eigenforms.

## The criterion
RH ⇔ the Weil distribution of the explicit formula is positive definite: W(f ∗ f̃) ≥ 0 for all test f. A quadratic-form statement, far stronger than positivity of a function.

## What we already have: local positivity
- `abs_rungFun_two_prime_pow` (S62/H2Package): |c(pᵉ)| ≤ (e+1)pᵉ for η(4z)⁶, the Ramanujan–Petersson bound, i.e. local RH for the Euler factor of H²(E_i × E_i). Its only input is |Re w²| ≤ N(w): positive definiteness of the norm form of ℤ[i].
- The same argument gives Hasse's |a_p| ≤ 2√p for η(4z)²η(8z)² (y² = x³ − x).
- CM eta quotients are where positivity is elementary; for Δ = η²⁴ the bound is Deligne (étale).

## Weil's proof in genus one (proposed Lean target)
Weil's RH for curves over 𝔽_q: Castelnuovo–Severi / Hodge index on C × C, with classes E×0, 0×E, Δ, Γ_Frob (our four curves with Γ_i replaced by the Frobenius graph). Positivity of deg on End(E): deg(1 − π) = p + 1 − a_p ≥ 0, and deg(m + nπ) ≥ 0 forces a_p² ≤ 4p.
- (a) Hasse bound for E_i from positive definiteness of the degree form on End(E) over 𝔽_p; then the Castelnuovo–Severi form on NS(E × E) (S42/S43/S51 classes, GaloisTate's `frobMap`). No étale cohomology needed.
- (b) Record the |c(pᵉ)| bound as local RH by norm positivity.
- (c) Calibration script only: explicit formula / Li coefficients λ_n ≥ 0 for L(η(4z)⁶, s).

## The global gap and the warning
- TatePole's L(η(4z)⁶, σ) > 0 (from η(4it)⁶ > 0) excludes only real zeros.
- Davenport–Heilbronn (1936): Epstein zetas of class number > 1 forms (e.g. x² + 5y²) have infinitely many zeros with Re s > 1, despite theta series, modularity and functional equation. Positivity must come through Euler products, i.e. Hecke eigenforms on the ladder, not lattice geometry alone. At i and ρ the Epstein zeta is a Dedekind zeta, which is why our orbit sums behave.
- Arakelov parallel: Kronecker's limit formula (K1) gives log(y|η|⁴), the archimedean Green's-function piece; the arithmetic Hodge index (Faltings–Hriljac) holds on arithmetic surfaces. Missing: a "Spec ℤ × Spec ℤ" for ζ itself (Connes' programme). A parallel, not a route.
