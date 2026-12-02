# Siegel modular forms, triple products and twists: how the Do matching sits in the Siegel picture

Note, 2 Dec 2026. Written in answer to the owner's question: do Siegel modular forms give a way to
model, or "dial in", twists, through their composability, their continuation and the monoid
structure?

Tags:
- `[read]` means checked in a source this session.
- `[rec]` means recalled, to be checked before any public use.
- `[ours]` points at our files.

**Terminology, stated plainly.**
- "Composability" here means **pullback**: restriction to block-diagonal `ℍ_a × ℍ_b ⊂ ℍ_{a+b}`, and
  the Siegel `Φ`-operator at the boundary.
- "Continuation" means the **meromorphic continuation in `s`** of Siegel Eisenstein series, with
  their functional equation.
- "Monoid" has an exact Siegel form: (lattices, `⊕`) maps to (theta series, `×`), in every degree.
  It is the higher-degree counterpart of our eta-quotient graded monoid.

The answer to the question is yes, in two precise and classical ways (§2 and §3). Our `λ` is an
instance of both.

## 1. The triple product is a Siegel restriction (composability)
- **Garrett (1987), Piatetski-Shapiro–Rallis (1987)** `[rec]`.
  - Restrict the degree-3 Siegel Eisenstein series `E⁽³⁾(Z, s)` to the diagonal
    `ℍ × ℍ × ℍ ⊂ ℍ₃`, then integrate against `f ⊗ g ⊗ h`.
  - The result is `L(f ⊗ g ⊗ h, s)` times `Γ`-factors and local integrals.
- **So `L(T_λ, s) = L(P, s−1)·L(Q₃λ̃², s)` (`CS-DO-MATCHING` §3) is the Petersson product
  `⟨E⁽³⁾|_{ℍ³}, E₂₅₆ ⊗ g₃ ⊗ f₂⟩`.**
  - Our S62 did the degree-2 case `[ours: S62/GarrettPullback.lean, SiegelEisenstein.lean]`:
    restrict `E⁽²⁾_k` to `ℍ × ℍ`, getting Rankin–Selberg and `L(Sym²)`.
  - S65 did the boundary: `Φ E⁽²⁾_k = E_k`.
- **Composability.** Pullbacks compose: `ℍ₃ ⊃ ℍ₂ × ℍ ⊃ ℍ × ℍ × ℍ`.
  - Restricting `E⁽³⁾` to `ℍ₂ × ℍ` first gives Garrett's expansion `Σ_F c_F · F(Z) · f_F(w)` over
    degree-2 eigenforms `F` and their lifts. Restricting further gives the triple.
  - The S62 formula is the first rung of this ladder `[ours]`.

## 2. Dial one: local sections choose where the sign sits (continuation and Siegel–Weil)
- **Siegel–Weil (Weil 1965; Kudla–Rallis 1988–1994)** `[rec]`: at the special point `s₀`,
  `E⁽ⁿ⁾(s₀)` is the genus average of theta integrals. The corpus already uses the degree-4
  instance `[ours: S46 stage 8, E₈⁽⁴⁾ = (286/691)Θ_{E₈⊕E₈} + (405/691)Θ_{D₁₆⁺}]`.
- **Coherent against incoherent (Kudla's programme)** `[rec]`.
  - The local data of `E⁽³⁾` at each place `v` is a choice of local quaternion algebra `B_v`. This
    is Harris–Kudla's local theta dichotomy, and it is the same as Prasad's `ε_v`.
  - **Coherent:** the `B_v` come from a global `B`. Then the central value is a theta period
    (Harris–Kudla 1991 and 2004; Ichino 2008).
  - **Incoherent:** an odd number of `B_v` are ramified. Then `E⁽³⁾(s₀) = 0`, and its derivative is
    a generating series of heights. Yuan–Zhang–Zhang's proof of the Gross–Kudla formula, in
    parallel weight 2, compares this derivative with heights of Gross–Kudla–Schoen cycles
    `[rec; S68-BB-WRAP-UP §2.5 has their Thm 1.3.3 read]`.
- **What our `λ` did, in these words.**
  - Untwisted, `P`'s balanced triple has sign set `{∞, 2}`: coherent, definite, central value.
  - `λ` flips `ε₂`, giving sign set `{∞}`. That is incoherent, and the nearby coherent algebra is
    `M₂(ℚ)`: heights, a cycle on modular curves.
  - **The twist is a change of the local Siegel–Weil section at 2.** That is the dial, and the
    continuation in `s` is what gives the derivative a meaning.

## 3. Dial two: Fourier coefficients against class-group characters (Böcherer)
- **Böcherer's conjecture (1986)**; refined Gan–Gross–Prasad for `SO(5) × SO(2)`, proved by
  Furusawa–Morimoto (2021+); explicit forms by Dickson–Pitale–Saha–Schmidt (2020) `[rec]`.
  - Let `F` be a degree-2 Siegel eigenform with Fourier coefficients `a(T)`, `T` positive binary
    quadratic forms.
  - Let `Λ` be a character of the class group of `K = ℚ(√−D)`.
  - Then `|Σ_{T ∈ Cl_K} Λ(T) a(T)|² ∼ L(½, π_F × AI(Λ))`.
- **Summing Fourier coefficients against an ideal-class character is a twist by an anticyclotomic
  character of `K`.** It is exactly the variable of Do's anticyclotomic Euler system.
- **Ties to the corpus.**
  - `Sp₄ ≅ Spin(3, 2)` ("genus two is orthogonal" `[ours: key fact, S41/S42]`). Böcherer's pair is
    the orthogonal pair `SO(2) ⊂ SO(5)`.
  - S65 computed the local factors of `a(T)` for Siegel Eisenstein series.
  - S66 has the class-number sums `H(n₀f²) = (2h/w)·(μχ ⋆ σ₁)(f)`. Those are `Λ = 1` instances
    `[ours: S65, S66/Hub]`.
- **Not yet done:** a numerical Böcherer check on `χ₁₀` or the Maass lifts of S66, with `K = ℚ(i)`
  and our `λ` (ring class group of `ℤ[8i]`, order 4).

## 4. The monoid, exactly
- **Lattices under `⊕` map to theta series under `×`, in every degree:**
  `θ⁽ⁿ⁾_{L⊕M} = θ⁽ⁿ⁾_L · θ⁽ⁿ⁾_M`.
- **Pullback is compatible with it:** `θ⁽ᵃ⁺ᵇ⁾_L |_{ℍ_a × ℍ_b} = θ⁽ᵃ⁾_L ⊗ θ⁽ᵇ⁾_L`.
- Characters multiply through discriminants. Siegel–Weil turns genus sums of this monoid into
  Eisenstein series.
- This is the degree-`n` counterpart of our graded eta monoid, where exponents, orders and
  characters add `[ours: ETA-MONOID.md, S69/EtaCharMul]`.
- **Our `λ` is a choice inside this monoid** (checked):
  - `λ(π) = conj (2/π)₄`, Gauss's biquadratic residue character of 2. Moreover `λ(π) = 1` exactly
    when `p = x² + 64y²`, which is Gauss's criterion (1828) `[rec for the attribution]`.
  - Exact at all 211 primes `p ≡ 1 (4)` below 3000, asserted in
    `scripts/numerics/zeta12_do_matching.py`.
  - So `θ_{ψ̄_Eλ}` (the curve `y² = x³ + 2x`, conductor 256) is the CM theta series of `32a2`
    re-weighted by `λ ∈ μ₄` over the four classes of binary forms of discriminant `−256`:
    `x² + 64y²`, `4x² + 4xy + 17y²`, and `5x² ± 2xy + 13y²`.
  - **Twisting a CM triple by a ring class character means choosing a `μ₄`-weighted combination of
    lattices of one genus.** Siegel–Weil and the pullback then carry that choice into the triple
    product.

## 5. What this suggests (not agreed; for the next stage)
1. **A Siegel-side check of the Do matching.**
   - Write `E₂₅₆, g₃, f₂` as (sums of) binary theta series with harmonic weights.
   - Read `L(T_λ)` as `⟨E⁽³⁾|_{ℍ³}, ·⟩` with the local section at 2 chosen by `λ`.
   - Check numerically that the definite (untwisted) triple has a non-zero Ichino period exactly
     when `L(P)L(Q₃) ≠ 0`. It is zero here, since both vanish.
2. **Böcherer with `K = ℚ(i)`, Λ = λ.** Test on `χ₁₀` and on S66's Maass lifts. Our S65 local
   factors give the `a(T)` exactly.
3. **The `p`-adic side.** The non-torsion class of `CS-DO-MATCHING` §4 is a value of a `p`-adic
   Garrett–Rankin `L`-function. Harris–Tilouine (2001) `[rec]` build such `p`-adic triple-product
   measures from `p`-adic families of Siegel Eisenstein series, pulled back. So the `p`-adic family
   of `E⁽³⁾` is a second route to that number.
