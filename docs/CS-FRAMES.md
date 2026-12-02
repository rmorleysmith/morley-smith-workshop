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
- `frame_moment_one_mod_four`: for `n ≡ 1 (4)`,
  `2 Σ_{γ : energy n} (2α)^k = r₂(n) · c_k(n + 4)`. Swapping the first pair, `swapFirst_bijOn`, carries the
  matched pairs onto the unmatched ones, so the matched sum is half the product sum.
- `latticeMoment_eq_zero`: `c_k(N) = 0` unless `4 ∣ k`. Multiplication by `i` permutes the
  representations.

The Cayley package (Lean, `TauTrack/Hub/CayleyFrame.lean`), with `A = 2α`, `B = 2β` as Gaussian integers:
- `norm_A_sub_norm_B`: `N(A) − N(B) = 4` (the determinant), and `norm_A_add_norm_B`.
- `A_mul`, `B_mul`: `2A(γδ) = A(γ)A(δ) + B(γ)B̄(δ)` and `2B(γδ) = A(γ)B(δ) + B(γ)Ā(δ)`. This is the
  `SU(1, 1)` product, doubled.
- `A_inv`, `B_inv`: `A(γ⁻¹) = Ā` and `B(γ⁻¹) = −B`.
- `A_sub_star_B`: `A − B̄ = 2(d − ci)`, the parity condition.
- `cayley_injective` and `cayley_surjective`: `γ ↦ (A, B)` is a bijection from `SL₂(ℤ)` onto
  `{(A, B) ∈ ℤ[i]² : N(A) − N(B) = 4, A ≡ B̄ mod 2}`.
- `B_eq_zero_iff`, `A_mul_of_B_eq_zero`, `B_mul_of_B_eq_zero`: energy zero is exactly the stabiliser of
  `i`, and on it `A/2` is a homomorphism to `ℤ[i]ˣ`.
- `cosh_dist_I_smul`: `cosh d(i, γi) = 1 + N(B)/2`. So `N(B) = 4 sinh²(d/2)` (`norm_B_eq_sinh_sq`) and
  `N(A) = 2 cosh d + 2` (`norm_A_eq_cosh`). The frame energy *is* the hyperbolic displacement of `i`,
  proved against Mathlib's metric on `ℍ`.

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
- Liouville's formula for `x² + y² + 3z² + 3w²` in Lean, as the identity `D log t = −φ(−q²)²φ(−q⁶)²`
  (§7). The σ side is already available from S51 (`logDeriv_eta_div_eta_mul`).
- The constant `2^{2k−2}π^{k+1}/(k − 1)!` as a theorem (Rankin–Selberg unfolding against `θ_k`).
- The Maass-form version, with the trivial character and `|u_j(i)|²`. There the odd forms vanish at
  `i`, the third instance of the sign pattern.

## 7. Tie-ins with the corpus (scan of 2 Dec 2026)
- **σ anchor at level 12** (`scripts/numerics/hauptmodul12_sigma.py`, exact `q`-series to `q^400`). The
  Hauptmodul `t = η(4z)⁴η(6z)²/(η(2z)²η(12z)⁴)` of CS-PADIC §8 satisfies
  - `D log t = −1 − Σ_d r_d d Σ σ(n) q^{dn}`, with `(r₂, r₄, r₆, r₁₂) = (−2, 4, 2, −4)`. This is the
    eta-monoid rule: exponents add, and log-derivatives are `E₂(dz)` combinations (S51
    `logDeriv_eta_div_eta_mul`, ETA-MONOID).
  - `D log t = −φ(−q²)²φ(−q⁶)²`, the theta series of `x² + y² + 3z² + 3w²` at `−q²`.
  
  Equating the two is Liouville's formula
  `r(n) = 4σ(n) − 8σ(n/2) − 12σ(n/3) + 16σ(n/4) + 24σ(n/6) − 48σ(n/12)`. The coordinate `t` of the CM
  orbit is therefore a σ-object. Its level-3 analogue is in Lean: `θ log(c³/b³) = a²`
  (S56 `CubicSystem.logDeriv_c_div_b`). At level 4 the analogue is Jacobi's four squares
  (S56 `Ladder32Eta`).
- **The sign pattern, both sides in Lean.** `latticeMoment_eq_zero` (moments vanish unless `4 ∣ k`) is the
  lattice side of S56 `CMZeros.levelOne_apply_I_eq_zero` (`f(i) = 0` unless `4 ∣ k`). The Bergman
  identity of §3 connects the two.
- **Hyperbolic distance.** `cosh_dist_I_smul` is the `z = i` case of the systole formula
  (`morley-smith-formal`, `ModularSystole.cosh_dist_smul`). Here it is proved directly in tau-track.
- **Eta quotients at level 12.** `t`, `θ₁` and `f₂ = η(2z)³η(6z)³` are elements of the eta monoid (S69
  `EtaCharMul`, `Eta26Form`). `2c_n = Σ_{a²+3b²=n}(a² − 3b²)` (S69 `EtaLattice`) is the `ℤ[ρ]` lattice
  moment, the conductor-12 twin of `c_k`.

