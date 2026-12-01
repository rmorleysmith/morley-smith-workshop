# Key fact: eta quotients form a graded monoid (1 Dec 2026)

Lean: `tau-track/TauTrack/S69/EtaCharMul.lean`. Source of the question: the June re-check
(`docs/FUGUE-RECHECK-2026-12-01.md` §4) and DICTIONARY §15. The owner flagged it as a key fact
that may give cleaner identities across our eta-quotient work.

## The statement

Fix a level `N`. An exponent vector is `r : {δ ∣ N} → ℤ`, and `η^r(z) = ∏ η(δz)^{r_δ}`.

1. **Exponents add**: `η^{r+s} = η^r · η^s` (`etaQuotient_add`).
2. **Weight and Newman's congruences add**: `Σ r_δ = 2k`, `Σ δ r_δ ≡ 0`, `Σ (N/δ) r_δ ≡ 0 (mod 24)`
   are additive conditions (`admissible_add`). So the vectors satisfying them form a **sublattice**
   `L₂₄ ⊂ ℤ^{d(N)}` (plus the parity of the weight).
3. **Cusp orders add**: Ligozat's order at each cusp `1/c`, `c ∣ N`, is a linear form in `r`
   (`etaQuotientOrder_add`). Holomorphy at the cusps is `ord_c(r) ≥ 0` for every `c`: a **rational
   polyhedral cone** `C`. Cuspidality is the interior.
4. **Characters multiply**: `χ_{r+s} = χ_r χ_s` (`etaQuotientChar_add`), and
   `M_k(χ) · M_l(ψ) ⊆ M_{k+l}(χψ)` (`mul_mem_functionCharSpace`).

Together: **`r ↦ η^r` is a homomorphism of graded monoids** from `L₂₄ ∩ C` to the ring
`⊕_{k,χ} M_k(Γ₁(N), χ)`, graded by weight and character (`etaQuotientModularForm_add`). The
trivial-character vectors are the kernel of `r ↦ χ_r`, a homomorphism to a finite group, so they
form a submonoid of finite index: the eta quotients on `Γ₀(N)` itself.

Classical: Newman (1957, 1959), Gordon–Hughes (1993), Ligozat (1975) for the criterion (Ono,
*Web of Modularity*, Thm 1.64–1.65). **Finite generation** follows from Gordan's lemma, since
`L₂₄ ∩ C` is the set of lattice points of a rational polyhedral cone. Its irreducible elements (the
Hilbert basis) are finite in number. Bhattacharya proved the corresponding finiteness for
irreducible holomorphic eta quotients of a given level ([Ramanujan J. 2019, arXiv:1602.02814](https://arxiv.org/abs/1602.02814));
Zagier conjectured the analogue for a given weight ([arXiv:1602.02825](https://arxiv.org/abs/1602.02825)).
Rouse–Webb (2015) studied when eta quotients span `M_k(Γ₀(N))`; Martin (1996) listed the
multiplicative ones; Mason (1985) the `M₂₄` cycle-shape eta products.

**One subtlety.** The monoid is not saturated in `ℤ^{d(N)}`. `η(2z)³η(6z)³ = (η(2z)η(6z))³`, but
`η(2z)η(6z)` is not admissible (`Σ δr_δ = 8`). The character is defined on `L₂₄` only, and the
factorisation of a form as an eta quotient need not pass through admissible factors.

## Where it applies in our corpus (proposals, not agreed)

- **A1, `f₁`'s blocks (S69 `F1Form`).** `F_i = E(dz)·θ(d′z)` with `E = η(3z)²η(12z)²/η(6z)` and
  `θ = η(2z)⁵/(η(z)²η(4z)²)`. Today `charF_eq` checks the four characters by a 2×2×2 case split
  on Kronecker symbols. By the key fact, `χ_{F_i} = χ_E(d)·χ_θ(d′)`: two characters, computed once,
  give all four. A cleaner proof, and it explains why all four are `χ₁₂`.
- **A2, the rungs (S56 `RungForms`).** `η(3z)⁸ = (η(3z)²η(9z)²)·…`, `η(4z)⁶`, `η(4z)¹⁴/η(8z)⁴`:
  each rung's character and cusp orders follow from those of lower rungs by addition. The rung
  ladder becomes a path in the graded monoid; the CM characters `χ₋₃`, `χ₋₄` appear as the grading.
- **A3, eta pairs (S52 `EtaPairForm`, `EtaPairEigen`).** `η(z)^a η(pz)^a`, `a(p+1) = 24`.
  Products of pairs at levels `p`, `q` give level-`pq` forms with characters multiplied, which is a
  family of test forms for Hecke multiplicativity.
- **A4, the Hilbert basis at our levels.** Compute (script, exact) the Hilbert basis of `L₂₄ ∩ C` at
  `N = 12, 16, 27, 32, 144`, graded by `(k, χ)`. Then check which of our forms are irreducible and
  how `f₂`, the rungs and the `F_i` factor. Bhattacharya's finiteness gives the frame.
- **A5, Γ₀(N) for stage 4 of S69.** The trivial-character submonoid gives honest `Γ₀(N)` forms, and
  products `f·ḡ` of a `χ`-form and a `χ`-form have trivial character: this is the Petersson
  integrand of stage 4 (`mul_mem_functionCharSpace` with `ψ = χ̄`).
- **A6, `M₂₄` and `Co₀` frame shapes (S70).** Mason's eta products of cycle shapes are points of
  these monoids; the frame shape `2³6³` of `f₂` (S70 notes) is one. Characters of products of frame
  shapes come from the key fact.
- **A7, spans and dimensions.** Rouse–Webb: the span of the monoid's degree-`k` part in
  `M_k(Γ₀(N), χ)`. Compare with dimension formulas at our levels, as an exact (rational) check.
