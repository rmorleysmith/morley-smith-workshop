# Parallels: the Lean proof of RH / Dirichlet GRH and our programme (supplementary)

26 Nov 2026. A side note: themes in the proof that our current work (S47 cycles, S46 Φ, S48 BSD) touches, to be
expanded as they arise. It does not redirect the plan. A full exposition is for later.

## Sources
- **lsernau/grh-lean** (https://github.com/lsernau/grh-lean). **Apache-2.0**, © 2026 Anthropic, PBC: code may be
  reused with attribution. It contains two editions: `grh/` (~300k lines) and `grh-compact/` (~76k lines of code),
  a shorter rewriting that follows Alpöge's method, with many steps argued differently. Proves Mathlib's
  `RiemannHypothesis` and GRH for all Dirichlet L-functions. Machine-checked (Lean v4.35.0, kernel replay,
  Comparator, standard axioms); per its README, not yet read through by a mathematician.
- Alpöge's original (17M lines): `leanprover-community/riemann-hypothesis`, **no licence**. Read statements only.
- Rubinstein et al., *The Alpöge–Claude proof … explained for the Riemann zeta function*, v2 (22 Nov 2026,
  265 pp.), https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/. RH is derived from one inequality (M)
  and two character estimates; (M) is reduced to 13 hypotheses, not proved there. Cite, do not copy.

## The route in one paragraph
This is Chebyshev's method with a better "integer": compare the **divisibility** of an object with its **size**.
- The object is a linear map between lattices: a chain of m **theta lifts between unitary groups** over a CM
  field.
- Its divisibility at inert primes comes from **CM derivatives** (Lubin–Tate formal groups of height two;
  Deuring reduction).
- Its size comes from **Siegel–Weil**, Rallis's inner-product formula and Chowla–Selberg / Kronecker's limit
  formula.
- Denominators are bounded by Galois cohomology (Selmer groups, p-adic Hodge theory); rank by a relative trace
  formula.
- Balancing m ≈ √x gives the exponent ½.

The proof does not use Weil positivity: Rubinstein's draft says positivity in the explicit formula was an
earlier form of its first step, later replaced by a Landau-type lemma.

## Parallels with our work
| Theme in the proof | Where it meets us | Grade |
|---|---|---|
| Lemniscate, CM by ℤ[i] (Rubinstein §III.12: the simplest case, worked in full) | `E_i`, `J4`, the four curves, `Γ_i` (S43, S47) | source |
| Theta series as kernels; theta lifts | `siegelTheta`, the Φ cone (S44–S46) | Lean + source |
| Siegel–Weil: Eisenstein = average of theta series | `ΦE_k = E_{k}^{(g−1)}`; the Eisenstein/cusp split | source |
| Unitary groups U(H) over K = ℚ(√−d) | Weil-type classes, `su(H)` vs `u(H)` (S43, S47 stage 5) | script / source |
| Chowla–Selberg periods | periods Ω of CM curves; the BSD ratio (S48) | source |
| Selmer groups, Galois representations | S48 BSD; the 691 extension (Ext¹(𝟙, –)) | source |
| Arakelov slopes of lattice maps (Bost) | systole / Epstein zeta as size (S45) | parallel |

## Small things to build alongside current work (not a redirection)
1. **Lemniscate divisibility at inert primes**: `v_p(A_a) ≥ ⌊ap/(p²−1)⌋` for the lemniscate sine. Classical
   (Katz; Bannai–Kobayashi) and self-contained on `E_i`. First check whether `grh-compact` already has it.
2. **Siegel–Weil in our language**: a dictionary entry linking `Θ`, Φ and Eisenstein series (the cone of
   `CATEGORY-TRANSLATION` §6).
3. **Exposition thread (later)**: Weil's explicit formula and positivity criterion; function-field RH via
   Hodge-index positivity, alongside our polarisations (`stdForm_self_J`). Kept separate because this proof does
   not go this way.

The owner's Hilbert–Pólya / Weil-positivity ideas are logged (private ideas log, 26 Nov 2026).
