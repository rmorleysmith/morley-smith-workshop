# S69: the functional equation of `L(P, s)` by Rankin–Selberg

Owner's choice, 1 Dec 2026: take the Rankin–Selberg route. Keep Hecke over `K = ℚ(ζ₁₂)` as a
parallel or later route.

## The identity (stage 0, done 1 Dec 2026)

The Hecke character of `P` splits (`scripts/numerics/zeta12_rankin_split.py`) as
`ψ = Φ₁∘N_{K/ℚ(i)} · Φ₂∘N_{K/ℚ(ρ)}`. Here:
- `f₁ = ∑ aₙqⁿ = ¼ ∑_{α ∈ ℤ[i]} Φ₁(α) q^{N(α)} ∈ S₂(Γ₀(288), χ₁₂)`, where `Φ₁(α) = ω₁(α)ᾱ` with
  `α ≡ 1 mod (2 + 2i)` and `ω₁` of order 8 on `𝔽₉^×`; the coefficients lie in `ℚ(√−2)`;
- `f₂ = ∑ bₙqⁿ = ⅙ ∑_{β ∈ ℤ[ρ]} ω₂(β)β² q^{N(β)} = η(2z)³η(6z)³ ∈ S₃(Γ₀(12), χ₋₃)`.

Checked exactly at every prime `p < 200` to order `T⁶` (`scripts/numerics/zeta12_rankin_selberg_p.py`):

  `L(ψ, s) = (1 + 27·9^{−s}) · L(2s − 3, χ₋₄) · D(s)`,   `D(s) = ∑ aₙbₙ n^{−s}`,

with `χ₋₄ = χ₁₂χ₋₃`, the product of the nebentypes.

The completed function is `Λ(s) = 20736^{s/2} Γ_ℂ(s) Γ_ℂ(s − 1) L(ψ, s)`, and it satisfies
`Λ(4 − s) = −Λ(s)`.
- `20736 = |d_K| · N𝔣 = 144²`.
- The Gamma factors come from the Hodge types `(2,1)` and `(0,3)`.
- PARI `lfuncheckfeq` gives `10⁻¹³⁵` with `W = −1` and fails with `W = +1` (printed only).

## What the corpus already has (reuse, do not redo)

- `Zeros/EisensteinTheta.lean`: `Θ_z(t) = ∑ e^{−πt|cz+d|²/y}`, with `Θ_z(1/t) = tΘ_z(t)` by
  two-variable Poisson summation, built from Mathlib's one-variable formula.
- `Zeros/EisensteinFE.lean`: continuation, `Λ(z, 1 − s) = Λ(z, s)`, residue `π`, and
  `SL₂(ℤ)`-invariance, via Mathlib's `WeakFEPair`.
- `S41/EpsteinFE.lean`, `S42/PlanarEpstein.lean`: the Epstein functional equation in every rank,
  and for the ideal lattices of imaginary quadratic fields.
- `RankinSelberg/`:
  - `Kernel.lean`: any nonnegative kernel `F` with finite moments gives a completed `Λ_F` with
    `Λ(1 − s) = Λ(s)`, poles and residues;
  - `Unfolding.lean`, `CosetSum.lean`: the strip and `Γ∞ \ PSL₂(ℤ)`;
  - `Trace.lean`: the level-`N` trace kernel;
  - `Identity.lean`, `Continuation.lean`, `LFunction.lean`: the level-one case;
  - `TwoForms.lean`: `f ⊗ ḡ` of equal weight by polarisation;
  - `Level11.lean`: `Γ₀(11)`.
- `Zeta12/JacobiHecke.lean`, `Zeta12/TateGlobal.lean`: `ψ`, `χ_f`, and Tate's `W = −1`. Stage 6
  must meet this.
- Eta-quotient and CM-theta technology: S54 (`modularity_curve32`, `modularity_curve27`, the
  Jacobi triple product), S56 (theta series on `ℍ`), and S62 (`IdealSum`).

## What is new

The existing machinery is weight 0, level 1 (or a trace to level 1), with no character, and pairs
forms of equal weight. Here the weights are 2 and 3, there are nebentypes, and the levels are 288
and 12. So the classical (Shimura) integral needs a weight-one Eisenstein series with character:

  `⟨f₂, f₁^ρ · E₁(·, s̄; χ)⟩_{Γ₀(N)} = c · Γ(s + 2)(4π)^{−(s+2)} D(s + 2)`,
  `E₁(z, s; χ) = ∑_{Γ∞\Γ₀(N)} χ(d) (cz + d)^{−1} Im(γz)^s`.

## Stages

0. **Identity and constants.** Done (above).
1. **Local identity in Lean.**
   - (a) Done 1 Dec 2026 (`S69/LocalRankin.lean`): for Hecke sequences `a, b` at a good prime,
     `(1 − e₁T + e₂T² − e₃T³ + e₄T⁴) ∑ aₖbₖTᵏ = 1 − PQT²` as formal power series. The order-4
     recurrence is a polynomial identity, and `satake_product` identifies the left factor.
   - (b) Done 1 Dec 2026 (`S69/HeckeSplit.lean`, `psi_split`): for every `π ∈ O_K` prime to 6,
     `χ_f(π)σ₁(π)²σ₇(π)³σ₁₁(π) = Φ₁(N₁π)·Φ₂(N₂π)`.
     - `Φ₁(a + bi) = (−1)^b ω₁(a + bi)(a − bi)`. The sign `(−1)^b` replaces the choice of a primary
       generator and makes `Φ₁` unit-invariant (`Phi1_mul_I`, `Phi1_neg`). For primary `α` it is
       Hecke's `ω₁(α)ᾱ` (`Phi1_of_even`).
     - `Φ₂(β) = ω₂(β)β²` is unit-invariant (`Phi2_mul_rho`, `Phi2_neg`).
     - Infinity types: `\overline{N₁π} = σ₁₁σ₇` and `N₂π = σ₁σ₇` (`normI_conj`, `normRho_spec`).
     - Finite parts: the check splits by the Chinese remainder theorem. At 2 it is
       `χ₂ = (−1)^{b(N₁π)}·ω₂(N₂π)` on the 12 units of `O/2` (`part_two`); at 3 it is `χ₃ = ω₁(N₁π)`
       on the 72 units of `O/3` (`part_three`). Since `N₁π ≡ π² mod 𝔭₃`, only `ω₁²` is seen there.
     - The Jacobi sums of `JacobiHecke` factor: `α₁α₂α₉ = Φ₁(N₁π)Φ₂(N₂π)` at the twelve primes
       (`jacobi_split_13` … `jacobi_split_277`).
   - (c) To do: the prime-power coefficients of `f₁`, `f₂` as Hecke sequences, from the ideal sums
     over `ℤ[i]` and `ℤ[ρ]`; `f₂ = η(2z)³η(6z)³` to the Sturm bound.
2. **Weight-one twisted theta inversion.** `Θ_z^{(1),χ}(t) = ∑ χ(d)(c z̄ + d) e^{−πt|cz+d|²/y}`.
   This is Poisson summation with a harmonic polynomial of degree 1 and a character, extending
   `Zeros/EisensteinTheta`. The Gauss sum of `χ` enters here.
3. **`E₁(z, s; χ)`.** Continuation and functional equation as a `WeakFEPair`, with weight and root
   number from stage 2.
4. **Unfolding at `Γ₀(N)` with nebentype.** Extend `Unfolding`/`CosetSum` from `Γ∞ \ PSL₂(ℤ)` to
   `Γ∞ \ Γ₀(N)` (cusp `∞`), and `Trace.lean` to complex-valued kernels of weight 1.
5. **Continuation and functional equation of `D`.** Combine stages 3 and 4 with Mathlib's Dirichlet
   functional equation for `L(2s − 3, χ₋₄)` and the factor `1 + 27·9^{−s}`. This gives
   `Λ(ψ, 4 − s) = W Λ(ψ, s)`.
6. **The sign.** Show that the `W` of stage 5 is `−1`, and that it equals Tate's `tateW` of
   `Zeta12/TateGlobal.lean`.

## Hecke over `K`: the parallel route

TauCeti's `main` branch, newer than our pin, has the functional equation of the partial zeta
function of every ideal class of every number field. That machinery handles the infinite unit
group, which has rank 1 for `K`; `ζ − 1` is a unit of infinite order. To use it we would add the
harmonic weight `σ₁(α)²σ₁₁(α)σ₇(α)³` (equivalently `\overline{N₁α}·(N₂α)²`) and the finite
character `χ_f`. This needs a TauCeti pin bump, which is the owner's decision. Keep it in reserve,
or run it as a parallel session.
