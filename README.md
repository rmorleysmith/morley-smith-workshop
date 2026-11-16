# Workshop — new formal results (private)

This is the private workspace for new Lean results. Each result lives in its own folder, is
stated separately from its proof, and is checked by Lean's comparator exactly as the
[Palomar registry](https://palomar-registry.org/) checks submissions. When a result is finished
it is **promoted**: copied to the public results repository, released with a DOI, and, if it is
research-level, submitted to Palomar. Nothing here is public until it is promoted.

Lean `v4.35.0`, Mathlib `v4.35.0`, every file in the module system.

## How a result moves

```
idea (private notes)  →  Workshop/<Name>/ (here, private)  →  public results repo  →  release + DOI  →  Palomar
```

1. **Start it.** `scripts/new-result.sh Name` creates `Workshop/Name/` from the template.
2. **State it.** Write the theorem in `Challenge.lean`, using only Mathlib definitions, with
   `sorry` as the proof. Keep it short: this is what a reader checks to know what was proved.
3. **Prove it.** Put definitions and lemmas in `Basic.lean` (and more files if needed).
4. **Connect them.** Restate the theorem word for word in `Solution.lean` and prove it from
   `Basic.lean`. List its name in `comparator.json`.
5. **Check it.** `scripts/check.sh` builds everything, runs the comparator on every result and
   checks every `formalization.yaml` against the v0.4 schema.
   A result passes when its Solution proves exactly the Challenge's statement using only Lean's
   three standard axioms. The same check runs on GitHub on every push.
6. **Describe it.** Fill in `formalization.yaml`: what it says in words, sources, what was
   original, how AI was used, what is not covered. Palomar requires this file.
7. **Promote it** when you are ready to make it public.

## Results

| Result | Statement | Status |
|---|---|---|
| [`Leibniz`](Workshop/Leibniz) | `L(1, χ₋₄) = π/4` | comparator passes; pilot, already public in fugue-formal |
| [`HeckePropagation`](Workshop/HeckePropagation) | sequences with the same Hecke recursion that agree mod `I` at the primes agree mod `I` everywhere; `σ_k` obeys the recursion | promoted to [morley-smith-formal](https://github.com/rmorleysmith/morley-smith-formal) (roadmap C1) |
| [`RamanujanCongruences`](Workshop/RamanujanCongruences) | for `k = 12, 16, 18, 20, 22, 26`, the cusp form `Δ E₄^a E₆^b` has coefficients `≡ σ_{k−1}(n)` mod 691, 3617, 43867, 283·617, 131·593, 657931 | promoted to [morley-smith-formal](https://github.com/rmorleysmith/morley-smith-formal) (roadmap C2) |
| [`RamanujanTau`](tau-track/TauTrack/RamanujanTau) | `τ : ℕ → ℤ` with the coefficients of `Δ` as values: multiplicative, the prime-power recursion, the product formula, and `τ(n) ≡ σ₁₁(n)` mod 691 | comparator passes (roadmap C3); separate package `tau-track/` with TauCeti pinned; not in CI yet |
| [`LevelEleven`](tau-track/TauTrack/LevelEleven) | The newform 11.2.a.a: `η(z)²η(11z)²` is a cusp form of weight 2 for `Γ₀(11)` with integer coefficients, spans `S₂(Γ₀(11))`, is fixed by its coefficients up to the Sturm bound `q²`, and satisfies the Hecke relations | comparator passes (first half of roadmap C4); separate package `tau-track/` with TauCeti pinned; not in CI yet |
| [`SerreDerivative`](tau-track/TauTrack/SerreDerivative) | `∂₁₂Δ = 0`, `DΔ = E₂Δ`; for every polynomial `P`, `D(P(E₂, E₄, E₆)) = (L_v P)(E₂, E₄, E₆)` with `L_v` the Lie derivative along Ramanujan's vector field on `ℂ³`; the `sl₂` relations among `L_v`, the weight derivation and `−12∂/∂X₀` (`Sl2.lean`) | comparator passes (roadmap S10(b), (c)); Challenge and proof import only Mathlib; a small result |
| [`SerreDerivative` (Hessian)](tau-track/TauTrack/SerreDerivative/Hessian.lean) and [`Zeros`](tau-track/TauTrack/Zeros/Eisenstein.lean) | `D²E₄`, `D²E₆`; the modular Hessian `k f D²f − (k+1)(Df)²` has no `E₂`; `H(E₄) = 960Δ`, `H(E₆) = −3024E₄Δ`; zeros of `E₄`, `E₆` are simple; `E₄ = 0` exactly on `Γ·ρ`, `E₆ = 0` exactly on `Γ·i`; the heights of the zeros are `(√3/2)/(c² − cd + d²)` and `1/(c² + d²)` | builds, standard axioms only (S21(a), S23(a)) |
| [`SerreDerivative` (`q`-expansions)](tau-track/TauTrack/SerreDerivative/QExpansion.lean) | `D` multiplies the `n`-th `q`-coefficient by `n`; van der Pol's identity `τ(n) = n²σ₃(n) + 60∑_{i+j=n}(4j² − 5ij)σ₃(i)σ₃(j)` as the `q`-expansion of `H(E₄) = 960Δ` (classical) | builds, standard axioms only (S23) |
| [`Zeros` (potential)](tau-track/TauTrack/Zeros/Potential.lean) | `y²Δ(y^s) = s(s − 1)y^s`; for `f` of weight `k`, `u = log(y^{k/2}\|f\|)` is invariant and `y²Δu = −k/2` off the zeros of `f` | builds, standard axioms only (S20(c), S21(c)) |
| [`SerreDerivative` (Rankin–Cohen)](tau-track/TauTrack/SerreDerivative/RankinCohen.lean) and [`HessianForm`](tau-track/TauTrack/SerreDerivative/HessianForm.lean) | `[f, g]₁ = k f Dg − l g Df` is a cusp form of weight `k + l + 2`; `[E₄, E₆]₁ = −3456Δ`; the modular Hessian of any level-one form of weight `k` is a cusp form of weight `2k + 4` | builds, standard axioms only (S23(b)) |
| [`Zeros` (Eisenstein terms)](tau-track/TauTrack/Zeros/EisensteinTerm.lean) | `y²Δ(Im(γz)^s) = s(s − 1) Im(γz)^s` for `γ ∈ SL(2, ℝ)`: every term of the real-analytic Eisenstein series is a Laplace eigenfunction | builds, standard axioms only (S22(c), part) |
| [`Zeros` (primes)](tau-track/TauTrack/Zeros/Primes.lean) | for `p` prime, `E₆` has a zero at height `1/p` iff `p ≢ 3 mod 4`; a zero of `E₄` at height `(√3/2)/p` forces `p ≢ 2 mod 3` | builds, standard axioms only (S24(a), part) |
| [`Zeros` (Eisenstein primes)](tau-track/TauTrack/Zeros/EisensteinPrimes.lean) | every prime `p ≡ 1 mod 3` is `c² − cd + d²`; for `p` prime, `E₄` has a zero at height `(√3/2)/p` iff `p ≢ 2 mod 3` | builds, standard axioms only (S24(a)) |
| [`Zeros` (real-analytic Eisenstein series)](tau-track/TauTrack/Zeros/RealEisenstein.lean) | `E*(z, s) = ∑ y^s/\|cz + d\|^{2s}` converges for `s > 1` and is `SL(2, ℤ)`-invariant; `E*(i, s) = ∑(c² + d²)^{−s}`, `E*(ρ, s) = (√3/2)^s∑(c² − cd + d²)^{−s}` | builds, standard axioms only (S22(c)) |
| [`Zeros` (two squares, Catalan)](tau-track/TauTrack/Zeros/TwoSquares.lean) | Jacobi: `#{a² + b² = n} = 4∑_{d∣n}χ₄(d)`; `∑(c² + d²)^{−s} = 4ζ(s)L(s, χ₄)`; `E*(i, 2) = (2π²/3)L(2, χ₄)`; `L(2, χ₄) = ∑(−1)^k/(2k+1)²` | builds, standard axioms only (S22(a), (b)) |
| [`Zeros` (hexagonal lattice)](tau-track/TauTrack/Zeros/EisensteinLattice.lean) | `#{c² − cd + d² = n} = 6∑_{d∣n}χ₋₃(d)`; `∑(c² − cd + d²)^{−s} = 6ζ(s)L(s, χ₋₃)`; `E*(ρ, 2) = (3π²/4)L(2, χ₋₃)` | builds, standard axioms only (S22(b), S24(c)) |
| [`Zeros` (ideal counts)](tau-track/TauTrack/Zeros/IdealCount.lean) | ideals of `ℤ[i]` of norm `n`: `(ζ * χ₄)(n)`; of prime norm `p`: `1 + χ₄(p)`; `E₆` has a zero at height `1/p` iff `ℤ[i]` has an ideal of norm `p`; `E*(i, s) = 4ζ_{ℚ(i)}(s)`; the same for `ℤ[ρ]`, `E₄`, `χ₋₃` | builds, standard axioms only (S24(a), (b) quadratic case) |
| [`Zeros` (class number values)](tau-track/TauTrack/Zeros/ClassNumberValues.lean) | `L(1, χ₋₄) = π/4`, `L(1, χ₋₃) = π/(3√3)`, `L(1, χ₋₇) = π/√7`, `L(1, χ₈) = log(1+√2)/√2` from the class number formula | builds, standard axioms only (S22(a)) |
| [`Laplace` (heat equation)](tau-track/TauTrack/Laplace/ThetaHeat.lean) | `∂²θ/∂z² = 4πi ∂θ/∂τ` for the Jacobi theta function | builds, standard axioms only (S20(a), rank one) |
| [`Siegel`](tau-track/TauTrack/Siegel) | The real symplectic group acts on the Siegel upper half-space: `CZ + D` is invertible, `(AZ + B)(CZ + D)⁻¹` is in `ℍ_n`, action law | comparator passes (Siegel track S1, foundation; not for Palomar on its own) |
| [`Siegel` (forms)](tau-track/TauTrack/Siegel/Form.lean) | Definition of Siegel modular forms; in degree one they are exactly Mathlib's level-one modular forms; theta series of an even unimodular lattice as a first example | builds (Siegel track S2); no Challenge file, since the statements are about our own definition; outlines in [`docs/PROOF-OUTLINES.md`](docs/PROOF-OUTLINES.md) |
| [`Siegel` (theta)](tau-track/TauTrack/Siegel/Theta.lean) | Theta series of a lattice in degree `n`: absolute convergence, bound on `Im Z ≥ c·1`, invariance under `Z ↦ Z + S` (even lattice) and `Z ↦ UZUᵀ`, `Θ(diag(Z₁, Z₂)) = Θ(Z₁)Θ(Z₂)`, `Θ_{L ⊕ M} = Θ_L Θ_M`, `Θ^{(2)}_{E8}(diag(τ₁, τ₂)) = E₄(τ₁)E₄(τ₂)` | builds, standard axioms only; holomorphic and bounded at infinity (`ThetaHolomorphic.lean`); inversion open |
| [`Siegel` (theta, inversion)](tau-track/TauTrack/Siegel/ThetaInversionGeneral.lean) | For `L` unimodular of rank `2k` and `Z ∈ ℍ_n`: `Θ_L(−Z⁻¹) = (−i)^{nk} det(Z)^k Θ_L(Z)`; for `L` even unimodular the factor is 1 (`ThetaInversion.lean` has the case `Z = τ·Y` and the lattice `Lⁿ`) | builds, standard axioms only |
| [`Siegel` (theta as a modular form)](tau-track/TauTrack/Siegel/ThetaForm.lean) | `Θ_L` is invariant in weight `k` under the subgroup of `Sp(2n, ℤ)` generated by `J`, translations and `GL(n, ℤ)`; `thetaForm : SiegelModularForm n k` assuming that subgroup is everything | builds, standard axioms only; the hypothesis is discharged in the next row |
| [`SiegelTheta`](tau-track/TauTrack/SiegelTheta) | The Palomar statement of the theta theorem, Mathlib only: for `L` even unimodular of rank `2k`, `Θ_L` converges absolutely, is holomorphic, bounded on `Im Z ≥ c·1`, and `Θ_L((AZ + B)(CZ + D)⁻¹) = det(CZ + D)^k Θ_L(Z)` for all of `Sp(2n, ℤ)` | comparator passes; **promoted 13 Nov 2026** to morley-smith-formal `tau-track/` at commit `258b936` together with `SymplecticGeneration` and the `Siegel/` files they need; ready to submit (see `~/Math/submissions/palomar/siegel.md`) |
| [`SymplecticGeneration`](tau-track/TauTrack/SymplecticGeneration) | `Sp(2n, ℤ)` is generated by `J`, the translations `(1 S; 0 1)` and the image of `GL(n, ℤ)` (`standardSubgroup_eq_top`) | comparator passes; Challenge and proof (`Siegel/Generators.lean`, `Siegel/Generation.lean`) import only Mathlib; not found in Mathlib, TauCeti (field case only), CFSG, Stacks, Weil, Mordell (13 Nov 2026) |
| [`Siegel` (theta is a modular form)](tau-track/TauTrack/Siegel/ThetaModular.lean) | For `L` even unimodular of rank `2k` and every degree `n`: `thetaModularForm : SiegelModularForm n k`; `Θ_L(γ·Z) = det(CZ + D)^k Θ_L(Z)` for all `γ ∈ Sp(2n, ℤ)`; `thetaE8 n : SiegelModularForm n 4` | builds, standard axioms only, no hypotheses (Siegel track S3 complete) |
| [`Siegel` (theta, any lattice; Fricke)](tau-track/TauTrack/Siegel/ThetaInversionLattice.lean) | For any lattice `L` of rank `2k`: `Θ_L(−Z⁻¹) = covol(L)^{−n}(−i)^{nk}det(Z)^kΘ_{L^∨}(Z)`; the Fricke form with `Z ↦ −(NZ)⁻¹`; `covol(Lⁿ) = covol(L)ⁿ` in even rank | builds, standard axioms only (Siegel track S12(a), (b)) |
| [`Siegel` (theta, Fourier)](tau-track/TauTrack/Siegel/ThetaFourier.lean) | Fourier expansion `Θ_L(Z) = ∑_T r_L(T) e^{πi tr(TZ)}` with `r_L(T)` the representation numbers; finitely many representations; `r_L(0) = 1`; only `T ≥ 0` occur | builds, standard axioms only |
| [`Siegel` (graded ring)](tau-track/TauTrack/Siegel/GradedRing.lean) | Each weight is a complex vector space; `⨁_k M_k(Sp(2n, ℤ))` is a commutative graded `ℂ`-algebra; evaluation on `ℍ_n` is an algebra homomorphism; powers | builds, standard axioms only (Siegel track S10(a)) |
| [`Siegel` (Hodge structure of a point)](tau-track/TauTrack/Siegel/Hodge.lean) | For `Z ∈ ℍ_n`: the complex structure `J_Z` on `ℝ^{2n}` with `J_Z² = −1`, `J_ZᵀJJ_Z = J`, positivity; the standard symplectic form is a Riemann form for it; `siegelHodgeStructure Z` and `siegelPolarization Z` in TauCeti's sense | builds, standard axioms only (Siegel track S11(a)); matrix part in `ComplexStructure.lean` |
| [`Siegel` (symplectic action on complex structures)](tau-track/TauTrack/Siegel/Equivariance.lean) | For `γ = (A B; C D) ∈ Sp(2n, ℝ)` and `g_γ = (Dᵀ Bᵀ; Cᵀ Aᵀ)`: `g_γ J_{γZ} = J_Z g_γ`; `g_γ` symplectic; `J_{γZ} = (εγε) J_Z (εγε)⁻¹` | builds, standard axioms only (Siegel track S11(b), matrix level) |
| [`Siegel` (orthogonal group of the lattice)](tau-track/TauTrack/Siegel/ThetaOrthogonal.lean) | `O(L)` acts on `Lⁿ`, commutes with `GL(n, ℤ)`, fixes every theta term; isometric lattices have equal theta series in every degree | builds, standard axioms only (S15(a)) |
| [`Siegel` (Fourier expansion: periodicity and contour shift)](tau-track/TauTrack/Siegel/Fourier.lean) | For a Siegel modular form: `F(Z + S) = F(Z)`; `F(U Z Uᵀ) = det(V)^k F(Z)`; `∫₀¹ F(Z + (x+it)N) e^{−2πim(x+it)} dx` does not depend on `t` | builds, standard axioms only (S4 stage A) |
| [`Siegel` (Cauchy's theorem with a parameter)](tau-track/TauTrack/Siegel/ParametricRect.lean) | For `K(x, w)` continuous on compact × unit square and holomorphic in `w`: the integral of `k(w) = ∫ K(x, w) dμ(x)` around the square is zero; if `k` is invariant under real translations then `k(i) = k(0)` | builds, standard axioms only, Mathlib only |
| [`Siegel` (Fourier coefficients)](tau-track/TauTrack/Siegel/FourierCoeff.lean) | `a(M) = F.coeff M`; the Fourier coefficient at `M` of `X ↦ F(Z + X + Xᵀ)` is `a(M) e^{πi⟨M, Z⟩}` for every `Z ∈ ℍ_n` | builds, standard axioms only (S4 stages B.2, C) |
| [`Siegel` (**the Fourier expansion**)](tau-track/TauTrack/Siegel/FourierExpansion.lean) | `F(Z) = ∑_M a(M) e^{πi⟨M, Z⟩}`, absolutely convergent; `a(M) = 0` unless `M` is symmetric, positive semidefinite, with even diagonal; `F` is bounded on every region `Im Z ≥ c·1`, `c > 0` | builds, standard axioms only (S4 stage D) |
| [`Siegel` (uniqueness, `GL(n, ℤ)` law)](tau-track/TauTrack/Siegel/FourierUnique.lean) | An absolutely convergent expansion determines the coefficients; `a(Vᵀ M V) = det(V)^k a(M)` for `V ∈ GL(n, ℤ)` | builds, standard axioms only (S4 stage E) |
| [`Siegel` (cusp forms)](tau-track/TauTrack/Siegel/CuspForm.lean) | `F ↦ a_F(M)` is linear; cusp forms (`a(M) = 0` unless `M` is positive definite) are a subspace of `M_k` | builds, standard axioms only |
| [`Siegel` (theta coefficients)](tau-track/TauTrack/Siegel/ThetaCoeff.lean) | For `L` even unimodular: the Fourier coefficient of `Θ_L` at `M` is the representation number `r_L(M)`; `Θ_L` is not a cusp form | builds, standard axioms only |
| [`Siegel` (Fourier–Jacobi expansion, degree two)](tau-track/TauTrack/Siegel/FourierJacobi.lean) | `F(τ, z, τ') = ∑_c φ_c(τ, z) e^{πi c τ'}`, only even `c ≥ 0`; `φ_c` has period 1 in `τ` and `z`; `φ_c(τ, z + λτ) = e^{−πi c(λ²τ + 2λz)} φ_c(τ, z)`; `F(τ', z, τ) = (−1)^k F(τ, z, τ')` | builds, standard axioms only (S5 first part, S17(b)) |
| [`Siegel` (Fourier–Jacobi coefficients of theta)](tau-track/TauTrack/Siegel/ThetaJacobi.lean) | For `L` even unimodular and `Θ⁽²⁾_L`: `φ_c(τ, z) = ∑_{v ∈ L, ‖v‖² = c} ϑ_L(τ; z, v)` | builds, standard axioms only (S17(b)) |
| [`Siegel` (modular law of the Fourier–Jacobi coefficients)](tau-track/TauTrack/Siegel/JacobiModular.lean) | `SL(2, ℤ) ⊂ Sp(4, ℤ)` acts by `(τ, z, τ') ↦ ((pτ+q)/(rτ+s), z/(rτ+s), τ' − rz²/(rτ+s))`; `φ_c((pτ+q)/(rτ+s), z/(rτ+s)) = (rτ+s)^k e^{πi c·rz²/(rτ+s)} φ_c(τ, z)`; `φ_0` does not depend on `z` | builds, standard axioms only (S5) |
| [`Siegel` (holomorphy of the Fourier–Jacobi coefficients)](tau-track/TauTrack/Siegel/JacobiHolomorphic.lean) | `(τ, z) ↦ φ_c(τ, z)` is complex differentiable on `Im τ > 0` | builds, standard axioms only (S5) |
| [`Siegel` (**Jacobi forms**)](tau-track/TauTrack/Siegel/JacobiForm.lean) | `JacobiForm k m`: holomorphic, modular law, elliptic law, expansion `∑ c(n, r) e^{2πi(nτ + rz)}` with `c(n, r) = 0` unless `r² ≤ 4nm`; `F.fourierJacobi m : JacobiForm k m` for `F` of degree two and weight `k`; `F(τ, z, τ') = ∑_{m ≥ 0} φ_m(τ, z) e^{2πi m τ'}` | builds, standard axioms only (S5) |
| [`Siegel` (Siegel's `Φ` operator, degree two)](tau-track/TauTrack/Siegel/SiegelPhi.lean) | `Φ F : ModularForm 𝒮ℒ k` (Mathlib's level-one modular forms), `(Φ F)(τ) = φ_0(τ, 0) = ∑_{n ≥ 0} a(2n 0; 0 0) e^{2πi n τ}` | builds, standard axioms only (S6 for degree two) |
| [`Siegel` (cusp forms are the kernel of `Φ`)](tau-track/TauTrack/Siegel/SiegelPhiCusp.lean) | For `F` of degree two: `a(M) = 0` for all `M` not positive definite `⟺ Φ F = 0` | builds, standard axioms only |
| [`Siegel` (`Φ` as a limit; linear, multiplicative; theta)](tau-track/TauTrack/Siegel/SiegelPhiHom.lean) | `F(diag(τ, τ')) → (Φ F)(τ)` as `Im τ' → ∞`; `Φ` is linear with kernel the cusp forms; `Φ(FG) = Φ(F)Φ(G)`; `Φ(Θ⁽²⁾_L) = Θ_L` | builds, standard axioms only |
| [`Siegel` (the operators `V_l`, coefficient formula)](tau-track/TauTrack/Siegel/JacobiV.lean) | `V_l φ = ∑_{ad = l} a^{k−1} d^{−1} ∑_{b mod d} φ((aτ + b)/d, az)` has coefficients `∑_{a ∣ (n, r, l)} a^{k−1} c(nl/a², r/a)` | builds, standard axioms only |
| [`Siegel` (`V_l` on Jacobi forms)](tau-track/TauTrack/Siegel/JacobiVForm.lean) | Hermite normal form of integral `2 × 2` matrices of determinant `l`; `V_l : J_{k,m} → J_{k,ml}` (`JacobiForm.V`) | builds, standard axioms only |
| [`Siegel` (the Maass relation)](tau-track/TauTrack/Siegel/Maass.lean) | `IsMaass`: `A(n, r, l) = ∑_{a ∣ (n, r, l)} a^{k−1} A(nl/a², r/a, 1)`; the Maass space is a subspace; `F` has the relation `⟺ φ_l = V_l φ_1` for all `l ≥ 1` (uses uniqueness of Jacobi coefficients, `JacobiUnique.lean`) | builds, standard axioms only |
| [`Siegel` (Hecke operators)](tau-track/TauTrack/Siegel/Hecke.lean) | any degree `n`: `O(m)` = integral matrices of similitude `m`; `Sp(2n, ℤ)\O(m)` is finite; every coset has a block triangular representative ([`HeckeTriangular.lean`](tau-track/TauTrack/Siegel/HeckeTriangular.lean)); the slash by a triangular symplectic matrix keeps holomorphy and boundedness ([`SlashTriangular.lean`](tau-track/TauTrack/Siegel/SlashTriangular.lean)); `heckeSum m F = ∑ F∣(γ/√m)` is a Siegel modular form, linear in `F`, the identity for `m = 1`; `hecke k m` in degree two with the classical normalisation | builds, standard axioms only |
| [`Siegel` (`T(p)` in degree two)](tau-track/TauTrack/Siegel/HeckeFourier.lean) | `Γγ = Γγ'` iff `γ' J γᵀ ≡ 0 mod m` ([`HeckeCosets.lean`](tau-track/TauTrack/Siegel/HeckeCosets.lean)); for `p` prime `Sp(4, ℤ)\O(p)` has exactly `p³ + p² + p + 1` elements, with explicit representatives ([`HeckeRep.lean`](tau-track/TauTrack/Siegel/HeckeRep.lean)); the expansion `F = ∑ A(n, r, m) e^{2πi(nτ + rz + mτ')}` and uniqueness ([`FourierDegreeTwo.lean`](tau-track/TauTrack/Siegel/FourierDegreeTwo.lean)); the coefficients of `T(p)F`: `A(pn, pr, pm) + p^{2k−3}A(n/p, r/p, m/p) + p^{k−2}A(pn, r, m/p) + p^{k−2}∑_v A((n + rv + mv²)/p, r + 2mv, pm)`; on `A(n, 0, 0)` it is `(1 + p^{k−2})` times the degree one `T_p` | builds, standard axioms only (S18(b)) |
| [`Siegel` (Lagrangian Grassmannian)](tau-track/TauTrack/Siegel/Lagrangian.lean) | `L_Z` = column space of `(Z; 1)`; `L_Z` is isotropic iff `Z` is symmetric; `M·L_Z = L_{M·Z}`: the action on `ℍ_n` is the linear action on subspaces | builds, standard axioms only (S19(a)) |
| [`Siegel` (`T(p)`, `Φ` and Lagrangians mod `p`)](tau-track/TauTrack/Siegel/HeckePhi.lean) | `Φ(T(p)F) = (1 + p^{k−2}) T_p(ΦF)` as modular forms; `T(p)` preserves cusp forms; `O(p) = Γ diag(1, 1, p, p) Γ` in degree two ([`HeckeDouble.lean`](tau-track/TauTrack/Siegel/HeckeDouble.lean)); in any degree the row space of `γ ∈ O(m)` modulo `m` is its own orthogonal complement and determines the coset `Γγ` ([`HeckeLagrangian.lean`](tau-track/TauTrack/Siegel/HeckeLagrangian.lean)) | builds, standard axioms only (S18(c), S19(b)) |
| [`Siegel` (Lagrangian count)](tau-track/TauTrack/Siegel/LagrangianCount.lean) | `\|L\|·\|L^⊥\| = m^{2n}` for submodules of `(ℤ/m)^{2n}`; the row space of a Hecke coset has `m^n` elements | builds, standard axioms only (S26(a), S19(b)) |
| [`Siegel` (periodic functions on the torus)](tau-track/TauTrack/Siegel/TorusLift.lean) | A `ℤ^d`-periodic function on `ℝ^d` as a function on `UnitAddTorus d`; Fourier coefficients as integrals over the unit box; pointwise convergence when the coefficients are summable; translation law; an absolutely convergent Fourier series determines its coefficients | builds, standard axioms only, Mathlib only (S4 stage B.1; uniqueness added 15 Nov 2026) |
| [`Siegel` (degree-two theta, coupled form)](tau-track/TauTrack/Siegel/ThetaCoupled.lean) | `Θ⁽²⁾(τ, z, τ') = ∑_v e^{πi‖v‖²τ'} ϑ_L(τ; z, v)`; the inner sum has period 1 in `z` and `ϑ(τ; z+τ, v) = e^{−πi‖v‖²(τ+2z)} ϑ(τ; z, v)` | builds, standard axioms only (S17(a)) |
| [`Siegel` (Kähler structure)](tau-track/TauTrack/Siegel/Kaehler.lean) | On `ℍ_n`: `h_Z(U,V) = tr(Y⁻¹ U Y⁻¹ Vᴴ)` is Hermitian, positive definite and invariant under `Sp(2n, ℝ)`; `h = g − iω`; `dω = 0`; `g = 4 Re ∂∂̄(−log det Y)`; the action is holomorphic with derivative `(CZ+D)⁻ᵀ U (CZ+D)⁻¹` | builds, standard axioms only (S11(e)); derivatives in `KaehlerCalculus.lean` |
| [`Siegel` (quadratic Hamiltonians)](tau-track/TauTrack/Siegel/Hamiltonian.lean) | `sp(2n, ℝ)` = fields `−JK` of quadratic Hamiltonians; commutator = Poisson bracket; `exp(tA) ∈ Sp(2n, ℝ)`; the oscillator of `Z ∈ ℍ_n` has field `−J_Z` and flow `cos t − sin t·J_Z` | builds, standard axioms only (S15(b)) |
| [`Siegel` (orthogonal–symplectic pair)](tau-track/TauTrack/Siegel/DualPair.lean) | `S ⊗ J` alternating; `g ⊗ γ` preserves it for `g ∈ O(S)`, `γ ∈ Sp(2n)`; the factors commute | builds, standard axioms only (S15(c)); Mathlib only |
| [`Cohomology` (period cocycles)](tau-track/TauTrack/Cohomology/PeriodCocycle.lean) | For a 1-cocycle `φ : SL(2, ℤ) → V_w` (binary forms, `w` even) with `φ(T) = 0`: `φ(S)` lies in TauCeti's period-polynomial space `W_w`; cocycles are determined by `φ(S)`, `φ(T)` | builds, standard axioms only (S13(b), first half) |
| [`TwoRings`](tau-track/TauTrack/TwoRings/Basic.lean) | `q ↦ q^d` is an endomorphism of the ring of `q`-series; `g • F = ∑ g(d)F(q^d)` makes `q`-series without constant term a module over the Dirichlet ring, with `g • qSeries f = qSeries (g * f)`; Lambert series `n^k • q/(1−q) = ∑ σ_k(n)qⁿ`; `M_*(SL(2, ℤ))` is Noetherian (`Noetherian.lean`) | builds, standard axioms only (S16(a), (b)); `Basic.lean` imports only Mathlib |
| [`TwoRings` (cusp forms as a graded module)](tau-track/TauTrack/TwoRings/CuspModule.lean) | `⨁ S_k(Γ)` is a graded module over `⨁ M_k(Γ)`; at level one it is free of rank one on `Δ` (`CuspModuleFree.lean`: `M_* ≃ S_*`, `f ↦ f • Δ`) | builds, standard axioms only (S16(c)) |
| [`TwoRings` (`E₄² = E₈`)](tau-track/TauTrack/TwoRings/SigmaSeven.lean) | `E₄² = E₈`; `σ₇(n) = σ₃(n) + 120 ∑_{i+j=n} σ₃(i)σ₃(j)`; the Lambert-series form using both products | builds, standard axioms only (S16(e)); imports only Mathlib |
| [`TwoRings` (Hecke operators)](tau-track/TauTrack/TwoRings/Hecke.lean) | `T_n = ∑_{ad=n} a^{k−1}V_aU_d` on `q`-series; `T_p = U_p + p^{k−1}V_p`; agrees with TauCeti's `T_n` on level-one forms; `E_k` are common eigenvectors with eigenvalue `σ_{k−1}(n)` | builds, standard axioms only (S16(d)) |
| [`Siegel` (block-diagonal restriction)](tau-track/TauTrack/Siegel/BlockDiagonal.lean) | `Sp(2n) → Sp(2(n+m))`; for `F` of degree `n+m`: `F(diag(γZ₁, Z₂)) = det(CZ₁+D)^k F(diag(Z₁, Z₂))` | builds, standard axioms only (S10(d); the restriction is holomorphic) |
| [`Siegel` (restriction as a modular form)](tau-track/TauTrack/Siegel/BlockRestriction.lean) | `Z₁ ↦ F(diag(Z₁, Z₂))` is a Siegel modular form of degree `n` and weight `k` (`SiegelModularForm.restrictLeft`) | builds, standard axioms only (S10(d), uses S4) |
| [`Cohomology` (presentation of `PSL(2, ℤ)`)](tau-track/TauTrack/Cohomology/Presentation.lean) | `PSL(2, ℤ)` is the free product of `C₂ = ⟨S⟩` and `C₃ = ⟨TS⟩`: for `s² = 1`, `u³ = 1` in any group there is a unique homomorphism `S ↦ s`, `TS ↦ u` | builds, standard axioms only; not found in Mathlib or TauCeti (13 Nov 2026); candidate for a Palomar folder |
| [`Cohomology` (period polynomials = parabolic cocycles)](tau-track/TauTrack/Cohomology/PeriodCocycleIff.lean) | For `w` even, `2` invertible: `P ∈ W_w ⟺ P = φ(S)` for a 1-cocycle `φ : SL(2, ℤ) → V_w` with `φ(T) = 0`; the cocycle is unique | builds, standard axioms only (S13(b) complete) |
| [`Cohomology` (parabolic cohomology)](tau-track/TauTrack/Cohomology/Parabolic.lean) | `H¹_par(SL(2, ℤ), V_w)` as parabolic cocycles modulo coboundaries; `W_w ⧸ ⟨X^w − Y^w⟩ ≃ H¹_par` (characteristic zero); the binary forms fixed by `T` are the multiples of `Y^w` | builds, standard axioms only (S13(b)) |
| [`Cohomology` (Eichler–Shimura)](tau-track/TauTrack/Cohomology/EichlerShimura.lean) | For `w` even, `w ≠ 0`: `S_{w+2} × S_{w+2} ≃ H¹_par(SL(2, ℤ), V_w ⊗ ℂ)`; `dim H¹_par = 2 dim S_{w+2}` | builds, standard axioms only; the analytic input is TauCeti's `periodPolynomialEquiv` |
| [`Cohomology` (Eisenstein coboundary)](tau-track/TauTrack/Cohomology/EisensteinCoboundary.lean) | The coboundary of `Y^w` is a parabolic cocycle with value `X^w − Y^w` at `S` | builds, standard axioms only |
| [`Siegel` (Petersson)](tau-track/TauTrack/Siegel/Petersson.lean) | `det Im(M·Z) = det Im Z / |j|²`; the Petersson integrand `conj(F)·G·(det Im Z)^k` of two Siegel modular forms is `Sp(2n, ℤ)`-invariant | builds, standard axioms only; the integral itself is not yet defined |
Next: the Hecke and congruence track (C1–C4), planned in [`docs/ROADMAP.md`](docs/ROADMAP.md).

## Layout

```
Workshop/<Name>/Basic.lean        definitions and proofs
Workshop/<Name>/Challenge.lean    the statement only (with sorry)
Workshop/<Name>/Solution.lean     the statement again, proved from Basic
Workshop/<Name>/comparator.json   which theorems the comparator checks
Workshop/<Name>/formalization.yaml  the description Palomar requires
template/                         what new-result.sh copies
scripts/check.sh                  build + comparator on every result
docs/WHERE-THINGS-GO.md           Mathlib, Physlib, TauCeti, formal-conjectures, Palomar: what goes where
docs/ROADMAP.md                   the Hecke and congruence track
scripts/explore/                  numerical checks behind planned results
```

## How AI is used

The ideas are Richard Morley-Smith's. Claude, through Claude Code, helps formalise them in Lean
and write out the working. Correctness does not rely on trusting the AI: the Lean kernel checks
every proof, and the comparator checks that each proof matches its stated theorem using only
the standard axioms. Each result's `formalization.yaml` records how AI was used for it.
