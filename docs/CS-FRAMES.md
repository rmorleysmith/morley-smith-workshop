# CS-FRAMES: the square frame at the CM point `i`, arithmetic and spectral (2 Dec 2026)

The square-frame result (`SquareFrameEnergies`, public) said which energies occur. This sheet counts
them, weights them, and reads the weighted count spectrally. It is the trivial-level relative of the
CM-point sums of `CS-PADIC.md` §8a–8b.

## 1. Coordinates
For `γ = (a b; c d) ∈ SL₂(ℤ)`, the Cayley transform to the disc gives `γ ↦ [[α, β], [β̄, ᾱ]]`, with
- `2α = (a + d) + i(b − c)`,
- `2β = (a − d) − i(b + c)`,
- `|α|² − |β|² = 1`.

The frame energy is `n = |2β|² = (a − d)² + (b + c)²`, and `|2α|² = n + 4`. Also
`a² + b² + c² + d² = n + 2 = 2 cosh d(i, γi)`. So the energy is the hyperbolic distance from `i`, and
the frame bijection `(a, b, c, d) ↦ (2β̄, 2α)` is the Cayley transform written in integers.

## 2. Counting (Lean, `TauTrack/Hub/FrameCount.lean`)
- `card_framesSL`: `#{γ : energy n}` is
  - `16·(1⋆χ₋₄)(n)·(1⋆χ₋₄)(n + 4)` for even `n ≥ 2`;
  - `8·(1⋆χ₋₄)(n)·(1⋆χ₋₄)(n + 4)` for `n ≡ 1 (4)`;
  - `0` for `n ≡ 3 (4)`.
- `frame_moment_even`: for even `n`,
  `Σ_{γ : energy n} (2α)^k = r₂(n) · c_k(n + 4)`, where `c_k(N) = Σ_{u²+v²=N} (u + vi)^k`.
- `latticeMoment_eq_zero`: `c_k(N) = 0` unless `4 ∣ k`. Multiplication by `i` permutes the
  representations.

All three use only the standard axioms. The divisor sums `(1⋆χ₋₄)` are the coefficients of the weight-one
Eisenstein series `θ²` of `ℚ(i)`. The moments `c_k` are the coefficients of the CM form
`4θ_k = Σ_{α ∈ ℤ[i]} α^k q^{Nα}` of weight `k + 1`.

## 3. The spectral side (asserted, `scripts/numerics/frame_bergman_at_i.py`)
- **Bergman kernel at `i`.**
  `Σ_{γ ∈ SL₂(ℤ)} ᾱ^{−k} = (8π/(k − 1)) Σ_f |f(i)|²/⟨f, f⟩`, summed over eigenforms of level one. It is
  checked to 10⁻¹⁵ at `k = 12, 16, 20`. By §2 the left side is the shifted convolution
  `2^k Σ_N ε(N) r₂(N − 4) c_k(N)/N^k` of `θ²` against `θ_k`.
- **Sign.** For `k ≡ 2 (4)` both sides vanish. On the lattice side, `c_k = 0` is in Lean. On the form
  side, `f(i) = 0`. This is the same pattern as `S(l) = 0` at sign `−1` in CS-PADIC §8b.
- **Chowla–Selberg.** `f(i)(π/ϖ)^k = 1/64, 3/64, 9/64` for `Δ, ΔE₄, ΔE₈`. Here `ϖ` is the lemniscate
  period, and `E₄(i) = 3(ϖ/π)⁴`.
- **The CM value is a central value.** `L(f × θ_k, k) = 2^{2k−2} π^{k+1} |f(i)|²/(k − 1)!`.
  - The conductor is 16 and the sign is `+1`.
  - Checked to 10⁻³⁰, 10⁻²⁵ and 10⁻¹⁸ at `k = 12, 16, 20`.
  - There is no Petersson norm: the character `θ_k` has the larger weight, as for `S(l)`.
  - Note that `L(f, k/2)·L(f ⊗ χ₋₄, k/2)` is the wrong partner: the twist has sign `−1`, so it vanishes.
- **A Petersson norm from frames.** `⟨Δ, Δ⟩ = (8π/11)(ϖ/π)^{24}/(4096 Σ_γ ᾱ^{−12})`. The lattice
  count of `SL₂(ℤ)` around `i` computes `⟨Δ, Δ⟩`.

## 4. The chain, in one line
frame count (σ-type divisor sums, Lean) → weighted by `ᾱ^{−k}`, a shifted convolution of `θ²` and
`θ_k` → Bergman kernel `Σ|f(i)|²/⟨f,f⟩` → CM values `f(i) ∈ ℚ·(ϖ/π)^k` → central values
`L(f × θ_k, k)`. CS-PADIC §8a–8b runs the same chain at conductor 6, with a character
of `Pic(ℤ[6i])` and the form `η(2z)³η(6z)³` in place of the level-one forms.

## 5. Classical links
- Petersson: the Bergman/Poincaré kernel.
- Zagier (1977), "Modular forms whose Fourier coefficients involve zeta-functions of quadratic
  fields": kernel identities with shifted convolutions.
- Chowla–Selberg.
- Bertolini–Darmon–Prasanna: central values in the dominant-character range as squares of CM values.
- Hyperbolic lattice-point counting (Selberg, Patterson).

## 6. Open
- The `n ≡ 1 (4)` weighted sum in Lean, which carries the parity-swap correction.
- The constant `2^{2k−2}π^{k+1}/(k − 1)!` as a theorem (Rankin–Selberg unfolding against `θ_k`).
- The Maass-form version, with the trivial character and `|u_j(i)|²`. There the odd forms vanish at
  `i`, the third instance of the sign pattern.
