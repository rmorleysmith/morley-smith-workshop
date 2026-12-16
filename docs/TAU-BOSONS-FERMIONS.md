# Supplementary note: `1/Δ` against `Δ` — 24 bosons, their fermionic reciprocal, and the sign of `τ(n)`

26 November 2026. Recorded from the owner's question: *"Even in the original corpus I stated that I thought the `1/2` in
the grand Riemann hypothesis represented spin of fermions on the lattice. I think I was almost correct. I wonder if
Ramanujan's tau is the bosonic part, as scalar coefficients."*

Formatted in the style of `docs/PHYSICS-LINKS.md` (ready to append as entry **B5** once the `S51` loop is idle), with
companion script checks and exposition in `~/Math/l-functions-and-physics` (Note 18, `DERIVATIONS.md` 18.5, and
`scripts/siegel_simplices_hurwitz.py`).

---

### B5. `1/Δ` is 24 bosons; `Δ = ∑ τ(n) qⁿ` is its alternating reciprocal

- **Mathematics.**
  - Write `P(q) = ∏_{m ≥ 1} (1 − q^m)`. Its reciprocal expansion is the 24-coloured partition series
    `q / Δ(q) = P(q)^{−24} = ∑_{k ≥ 0} p_{24}(k) q^k` (`p_{24}(0) = 1`, `p_{24}(1) = 24`, `p_{24}(2) = 324`,
    `p_{24}(3) = 3200`), while `Δ(q) / q = P(q)^{+24} = ∑_{k ≥ 0} τ(k + 1) q^k`.
  - **Exact Cauchy reciprocity:** `∑_{j = 0}^k p_{24}(j) τ(k + 1 − j) = δ_{k, 0}` for every `k ≥ 0` (`[hand]`, asserted
    for `k ≤ 60` in `l-functions-and-physics/scripts/siegel_simplices_hurwitz.py`). At `k = 1`: `τ(2) + 24 τ(1) = −24 + 24 = 0`;
    at `k = 2`: `252 − 24·24 + 324 = 0`.
  - **Sign and growth contrast:** every `p_{24}(k) > 0`, growing sub-exponentially as
    `p_{24}(k) ∼ 2^{−1/2} k^{−27/4} e^{4π√k}` (Hardy–Ramanujan / Cardy, S38(e)), whereas `τ(n)` alternates in sign and
    satisfies Deligne's square-root bound `|τ(p)| ≤ 2 p^{11/2}` (`[source, S]`, S31(d)).
  - **Alternating lattice-sum form of `τ(n)`** (Dyson, *Missed Opportunities*, Bull. Amer. Math. Soc. **78** (1972),
    635–652; Macdonald's `A₄` affine denominator identity, `[source, S]`, asserted for `1 ≤ n ≤ 30` in
    `siegel_simplices_hurwitz.py`):
    `τ(n) = (1 / 288) ∑ ∏_{1 ≤ i < j ≤ 5} (x_i − x_j)` over `x ∈ ℤ⁵` with `∑ x_i = 0`, `x_i ≡ i (mod 5)` and
    `∑ x_i² = 10 n` (`288 = 1! 2! 3! 4!`).
    - At `n = 1` the unique tuple is `(1, 2, −2, −1, 0)`, giving `+288 / 288 = +1`.
    - At `n = 2` the unique tuple is `(1, −3, 3, −1, 0)`: `x₂` and `x₃` cross the hyperplane `x₂ = x₃`, flipping the
      sign of the Vandermonde determinant to `−6912 / 288 = −24 = τ(2)`.
    - Jacobi's `η(z)³ = ∑_{k ≥ 0} (−1)^k (2k + 1) q^{(2k+1)²/8}` (`Formal/Fugue/Partitions.lean`, `[Lean]`) gives the
      `A₁` factorisation `Δ = (η³)⁸`, an eight-fold product of alternating spin-multiplicity sums.
- **Physics** (`[memory]`, complementing A16 and B2).
  - Each factor `(1 − q^m)⁻¹ = 1 + q^m + q^{2m} + ⋯` is the partition function `tr_{\mathrm{Sym} V_m} q^H` of a bosonic
    oscillator mode (arbitrary occupation, all signs positive); 24 copies give `1/Δ`, the 24 transverse oscillators of
    the bosonic string (B2).
  - Flipping `(1 − q^m)^{−24}` upside down to `(1 − q^m)^{+24}` replaces symmetric powers `Sym` by alternating exterior
    powers `Λ` weighted by fermion parity `(−1)^F` (`1 − q^m` = occupation `0` minus occupation `1`: 24 fermionic / BRST
    ghost oscillator towers). This is the `q`-series (Ring A) twin of the Euler-product (Ring B) reciprocity
    `ζ(s) · ∑ μ(n) n^{−s} = 1` of the primon gas (A16):

    | Ring | Bosonic (`Sym`, no cancellation) | Fermionic / alternating (`Λ` with `(−1)^F`, square-root cancellation) |
    |---|---|---|
    | **Ring B (Dirichlet / primes)** | `ζ(s) = ∏_p (1 − p^{−s})⁻¹ = ∑ 1 · n^{−s}` | `1/ζ(s) = ∏_p (1 − p^{−s}) = ∑ μ(n) n^{−s}` (`RH ⇔ ∑_{n≤x} μ(n) = O(x^{1/2+ε})`, Ingham `[Lean]`) |
    | **Ring A (`q`-series / oscillators)** | `q/Δ(q) = ∏_m (1 − q^m)^{−24} = ∑ p_{24}(k) q^k` (`∼ e^{4π√k}`) | `Δ(q)/q = ∏_m (1 − q^m)^{+24} = ∑ τ(k + 1) q^k` (`|τ(p)| ≤ 2 p^{11/2}`, Deligne) |

  - Note on the critical-line `1/2`: analytically, `Re s = 1/2` is the exponent of unitary (`L²`) scaling
    `f(x) ↦ λ^{1/2} f(λx)` (geometrically, half-densities / spinor bundles `(dz)^{1/2}` on a curve; for weight `k = 12`
    the unnormalised centre is `k/2 = 6`, shifted to `1/2` by `τ(n)/n^{11/2}`). Arithmetically, in the primon gas it is
    the random-walk exponent `x^{1/2}` of `(−1)^F = μ(n)` (`FormalPNT`, `riemannHypothesis_iff_psiError`).
- **Later.**
  - Formalise the Cauchy reciprocity `∑_{j ≤ k} p_{24}(j) τ(k + 1 − j) = δ_{k,0}` on `ℤ⟦X⟧` in Lean (small, directly from
    `DeltaZ` and `PowerSeries.inv`).
  - Check whether Dyson's `A₄` tuple sum has a clean elementary proof via `η³` or `A₄` theta series suitable for a
    `morley-smith-formal` Challenge.
