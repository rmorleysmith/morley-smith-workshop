# The Galois group of ℚ(ζ₁₂) as an organising table (note, 30 Nov 2026)

For the main session to pick up after the φ₁₀,₁ / Kohnen work. Owner's request: fill this table out.
Lean on it for the all-genus identities, and use it as a source of leads for Hodge and the BSD curves.

## The object

`Gal(ℚ(ζ₁₂)/ℚ) ≅ (ℤ/12)^× ≅ (ℤ/2)²`. Its character table is the 4 × 4 Hadamard matrix `H₂ ⊗ H₂`,
with `HHᵀ = 4I`:

| | 1 | 5 | 7 | 11 | fixed field |
|---|---|---|---|---|---|
| 1 | + | + | + | + | ℚ |
| χ₋₄ | + | + | − | − | ℚ(i) |
| χ₋₃ | + | − | + | − | ℚ(√−3) |
| χ₁₂ | + | − | − | + | ℚ(√3) |

ℚ(ζ₁₂) = ℚ(i, √−3) is the smallest field that contains both of our CM curves:
- E_i: y² = x³ − x, level 32, S54/S62;
- E_ρ: 27a3, y² + y = x³, S54/S56.

## Why it organises the Tate result

For E_i × E_i, Frobenius acts on NS as `diag(χ₋₄(p), 1, 1, 1)` (`GaloisTate.lean`). Its trace is the
row combination `3·1 + 1·χ₋₄`. By row orthogonality, averaging over primes leaves 3, the pole order at
s = 2 (`TatePole.lean`). So "pole order = rank of the invariants" is Parseval for H, sampled by the primes.
Each NS class sits on one row, and that row's fixed field is where the class becomes rational.

## Fill-out tasks

1. **E_ρ × E_ρ.** Repeat the S62 Tate package with χ₋₃:
   - Frobenius on NS = `diag(χ₋₃(p), 1, 1, 1)`, using the graph of [ρ];
   - pole of order 3, rising to 4 over ℚ(√−3);
   - `L(η(3z)²η(9z)² ⊗ …)` positivity on the imaginary axis, as in `TatePole`;
   - ideal sums over ℤ[ρ], as in `IdealSum`.
2. **E_i × E_ρ.**
   - NS has rank 2 (the curves are not isogenous, so Hom = 0), and Frobenius acts trivially on it.
   - The χ₁₂ row carries no cycle. Record that as a theorem: the H² transcendental part is
     `ψ_i ⊗ ψ_ρ`, a Hecke character of ℚ(ζ₁₂).
   - Its L-function will be degree 4 over ℚ, and that is the place to check it.
3. **The table as a theorem.** Over each of the four fixed fields, give the rank of the
   Galois-invariant NS for E_i², E_ρ², E_i × E_ρ, and (E_i × E_ρ)². The rank should be
   `Σ_rows ⟨trace, row⟩` restricted to the subgroup fixing that field. Prove the counts in Lean from
   the Frobenius matrices.
4. **All genera.** Products `E_i^a × E_ρ^b`:
   - the Hodge/NS classes are tensor products, so the Frobenius trace on H^{p,p} cycles is a
     polynomial in χ₋₄ and χ₋₃;
   - pole orders then come from expanding that polynomial in the four rows.
   This should give a uniform formula for the Tate pole order in every dimension. It connects to S53
   (the vacuum sector of sp(2n)), the S62 (g) higher-genus orbit sums, and the central object
   (`docs/CENTRAL-OBJECT.md`).

## Leads

- **Hodge.** The rows are the Galois decomposition of the Hodge classes found in S43/S47/S51
  ("four curves give everything"). The twist classes, Weil-type and Schottky (S44), should land on
  identifiable rows. Check whether any class needs the χ₁₂ row: that would be a class not explained
  by either CM field alone.
- **BSD.**
  - The quadratic twists of 32a and 27a3 by χ₋₄, χ₋₃ and χ₁₂ are the BSD curves this table predicts
    are linked.
  - Twisting moves an L-value between rows.
  - Root numbers and ranks of the twists by 12-adic characters are a natural next batch, alongside
    the S51 ladders and the S56 BSD for 27a3.
  - Done 30 Nov 2026: every twist has rank 0, and Ш_an = 1 exactly; see Status.
- **Ribet's lemma at `ℓ = 2` (S73, 5 Dec 2026; `docs/S73-PLAN.md` §7.14).** The rows decide where
  the odd-order criterion of `S73/OddOrder.lean` applies to CM plane actions. `χ_D(ℓ) = ±1`
  (split or inert) gives a torus, of order prime to `ℓ`; `χ_D(ℓ) = 0` (ramified) can give an
  `ℓ`-part. At `ℓ = 2`: `E_i[2]` is trivial over `ℚ`. `E_ρ[2]` has image `GL₂(𝔽₂) ≅ S₃` over `ℚ`,
  of even order, and `𝔽₄ˣ ≅ C₃` over the `χ₋₃` field `ℚ(√−3)` (`isotropic_ribet_field`). In Lean
  since 5 Dec 2026 (`S73/RhoTwoTorsion.lean`, S73-PLAN §7.15): both Galois groups, the CM matrix
  `[[0, 1], [1, 1]]` of `[η]` on `E_ρ[2]` (the map `cmRho` of `GaloisRho.lean`), and
  `isotropic_ribet_cm_two`. The sign of the `S₃` is `χ₋₃` itself (discriminant `−27/16`).

## Status

Started 30 Nov 2026, after B1a/B1b (φ₁₂,₁, χ₁₂ eigen at every prime).

- **Task 1, E_ρ × E_ρ: done in Lean** (`TauTrack/Zeta12/`), standard axioms only.
  - `GaloisRho.lean`:
    - `frobMap_cmRho`: on y² + y = x³, Frob ∘ [c] = [c^p] ∘ Frob, with [c](x, y) = (cx, y).
    - `mem_NSRho`: NS is {x₃₄ = x₁₂, x₂₃ = x₁₂ + x₁₄}, of rank 4.
    - `conjRho_graphClass`: conjugation sends Γ_α to Γ_ᾱ.
    - `conjRho_graphRho`: Γ_ρ ↦ 3[E×0] + 3[0×E] − Δ − Γ_ρ.
    - `charpoly_frobNSRho`: the characteristic polynomial is (X − χ₋₃(p))(X − 1)³. Over ℤ the matrix is
      triangular, not diagonal, because Γ_ρ + Γ_ρ̄ has odd coefficients. The note's `diag(χ₋₃(p),1,1,1)`
      holds over ℚ.
    - `h2CharPoly_curve27(_galois)`: the Euler factor of H² at every p ≠ 3, with the algebraic part
      det(1 − pX·Frob | NS).
    - `finrank_galoisInvRho_primesNotThree` = 3 and `finrank_galoisInvRho_splitRho` = 4.
  - `TatePoleRho.lean`:
    - Θ_{A₂}(3it) > 0, from its q-series.
    - η(3it)²η(9it)²Θ_{A₂}(3it) > 0.
    - `L_eta27HexForm_ofReal_pos` (so L(f, 2) ≠ 0 and L(f, 3/2) ≠ 0).
    - `hasPoleOfOrder_LH2Rho`: a pole of order 3 at s = 2, equal to the invariant rank over ℚ.
    - `tate_shape_eisenstein`: order 4 over ℚ(√−3), equal to the rank of NS.
  - `IdealSumRho.lean` (the analogue of S62's `IdealSum`), done 30 Nov 2026:
    - `psiRhoIdeal`: ψ(𝔞) summed over the six generators; `psiRhoIdeal_eq_primary` says it is α² for
      the primary generator α (α ≡ 2 mod 3, TauCeti's `IsPrimaryEisenstein`) when 3 ∤ N𝔞, and
      `psiRhoIdeal_eq_zero_of_three_dvd` says it vanishes when 3 ∣ N𝔞.
    - `idealCoeff_psiRhoIdeal`: **Σ_{N𝔞 = n} ψ(𝔞) = c(n)**, the coefficients of
      η(3z)²η(9z)²Θ_{A₂}(3z). The primary lattice points go to S54's `heckeFibre` (A² + 27B² = 4n,
      A ≡ 2 mod 3) by x₀ = 3B, x₁ = (3B − A)/2; the ρ-part −3AB cancels under B ↦ −B, and the rest is
      S54's `four_mul_coeff_eta27HexSeries`.
    - `LH2Eis_eq`: L(H²/ℚ(√−3), s) = ζ_{ℚ(√−3)}(s − 1)⁴ L(ψ, s) L(ψ̄, s)
      = (ζ(s − 1)L(χ₋₃, s − 1))⁴ L(f, s)² on Re s > 5/2.
    - `tate_ErhoErho_ideals`: pole of order 4 at s = 2, the rank of the split-prime invariants.
    - Numerics: `scripts/numerics/zeta12_rho_ideal_sums.py` (n ≤ 400).
- **Task 2, E_i × E_ρ: done** (`MixedProduct.lean`).
  - `mem_NSiRho`, `finrank_NSiRho = 2`, `NSiRho_eq_span`: NS is ⟨E×0, 0×E⟩, because 1, i, ρ, iρ are
    independent over ℚ (`int_lin_indep_i_rho`, from the irrationality of √3).
  - `mixedTensorCharPoly_eq_prod`: Frobenius on H¹(E_i) ⊗ H¹(E_ρ) has det(1 − X·F) = ∏(1 − αᵢβⱼX).
    When a = b this is S41's `tensorCharPoly` (`mixedTensorCharPoly_self`).
  - `eval_inv_mixedTensorCharPoly`: det(1 − p⁻¹F) = (a − b)²/p. So p is an eigenvalue exactly when
    the reductions are isogenous over 𝔽_p.
  - `trace_mul_eq_zero`: a_p(E_i)·a_p(E_ρ) = 0 unless p ≡ 1 (mod 12).
  - `sq_trace_eq_iff`: a_p(E_i)² = a_p(E_ρ)² iff p ≡ 11 (mod 12).
  - `mixedTensorCharPoly_eleven`: at those primes the factor is (1 − pX)²(1 + pX)².
  - `no_eigenvalue_pm_p_off_chi12`: no eigenvalue ±p elsewhere (no Tate class over 𝔽_p or 𝔽_{p²}).
  - So the χ₁₂ row is exactly where the two reductions become isogenous. The ±p classes cancel in
    the trace, and no divisor class lifts.
  - Not done: the degree-4 L-function L(ψ_i ⊗ ψ_ρ, s) itself. Its nonvanishing at s = 2 is
    Rankin–Selberg / Hecke and is not in Lean.
- **Task 3, the table: done** (`Table.lean`, `zeta12_table`). Over ℚ, ℚ(i), ℚ(√−3), ℚ(√3), ℚ(ζ₁₂):
  - E_i²: 3, 4, 3, 3, 4;
  - E_ρ²: 3, 3, 4, 3, 4;
  - E_i × E_ρ: 2 throughout;
  - (E_i × E_ρ)²: 6, 7, 7, 6, 8 (as NS(E_i²) ⊕ NS(E_ρ²); the decomposition itself is a reading).
- **Task 4, all genera: done** (`AllGenera.lean`; numerics `scripts/numerics/zeta12_all_genera.py`,
  which checks the model by exact linear algebra on Λ^{2k}).
  - Model: on the Hodge classes e_R f_S e′_U f′_V of E_i^a × E_ρ^b, Frobenius at an inert prime
    swaps R ↔ S (or U ↔ V) with sign +1, since F e = f and F f = −pe give (−p)^r(−1)^{r²} = p^r.
  - `trace_rows`: the trace is c₁ + χ₋₄c₄ + χ₋₃c₃ + χ₁₂c₁₂, with
    c = Σ_{r+u=k} T_±(C(a,r))·T_±(C(b,u)), T₊(n) = C(n+1,2) and T₋(n) = C(n,2).
  - `burnside_*`: the invariant counts are c₁ over ℚ, c₁ + c₄ over ℚ(i), c₁ + c₃ over ℚ(√−3),
    c₁ + c₁₂ over ℚ(√3) and the sum of all four over ℚ(ζ₁₂).
  - **Answer to the Hodge lead.** `rowTwelve_one`: no divisor on any E_i^a × E_ρ^b sits on the χ₁₂
    row. `rowTwelve_two_two_two`: in codimension 2 on (E_i × E_ρ)² there is exactly one such class,
    D_i·D_ρ, the product of the two anti-invariant divisors. It is defined over ℚ(√3) and over none
    of ℚ, ℚ(i), ℚ(√−3). It needs both CM fields at once.
  - `rows_two_two_two`: 18 = 11 + 3 + 3 + 1.
- **The BSD twists: rank 0 over ℚ in Lean** (`Twists.lean`, `Rank432.lean`, `RankFermat.lean`,
  `Rank432b.lean`, `Rank288.lean`; numerics `scripts/numerics/zeta12_bsd_twists.py`).
  - `frobeniusTrace_shortW_twist`: a_p(y² = x³ + ad²x + bd³) = χ_d(p)·a_p(y² = x³ + ax + b), by
    x ↦ dx in the character sum.
  - Twisting a curve by its own CM character changes no trace, since a_p = 0 at the inert primes
    (`quadraticChar_neg_one_mul_frobeniusTrace_curve32`,
    `quadraticChar_neg_three_mul_frobeniusTrace_curve27`). So the four rows give two isogeny classes
    per curve (`twist_rows_curve32`, `twist_rows_curve27`):
    - E_i: 32a on the rows 1, χ₋₄, and y² = x³ − 9x (conductor 288) on the rows χ₋₃, χ₁₂.
    - E_ρ: 27a on the rows 1, χ₋₃ (y² = x³ + 16 and the Fermat cubic y² = x³ − 432, 27a1), and
      conductor 432 on the rows χ₋₄, χ₁₂ (y² = x³ − 16 and y² = x³ + 432).
  - Ranks over ℚ by explicit 2-descent in TauCeti's `μ` framework, all 0:
    - 27a3 (S52 `Rank27`); y² = x³ − 16, x³ − 432, x³ + 432 (`finrank_point_curve432`,
      `finrank_point_curveFermat`, `finrank_point_curve432b`). Each model y² = x³ + a has k³a = 2
      for k = ∓2, ∓6, so γ = kT has γ³ = −2 and the descent algebra is ℚ(∛2) every time; the unit
      class [−(1 + γ)] gives i = 0 with 2·ii = −d², 6·ii = −d², 6·ii = d², and modulo 4 every
      coordinate is even, so infinite descent kills it.
    - y² = x³ − 9x (`finrank_point_curve288`): the cubic splits as x(x − 3)(x + 3), so the descent
      algebra is ℚ³ by evaluation at 0, 3, −3. Each of x, x − 3, x + 3 is d·s² with d | 6; of the
      32 sign-compatible classes only the four images of E(ℚ)[2] survive (`classes_288`), the
      other 28 die modulo 8 (two of them after first showing 6 | t). So #E(ℚ)/2E(ℚ) ≤ 4 ≤ #E(ℚ)[2].
      This is the congruent number curve for n = 3: the classical fact that 3 is not a congruent
      number, reached here from the χ₋₃ row of the table.
    - So all four twists of E_ρ by the characters of ℚ(ζ₁₂) have rank 0 in Lean.
  - Numerics (PARI, exact: modular symbols give L(E, 1)/ω₁ as a rational, no floats asserted):
    every twist has root number +1 and Ш_an = 1 exactly, with L/ω₁ = 1/4 (32a), 1 (288),
    1/9 (27a3), 1/3 (27a1), 1 (both models of conductor 432). Since
    E(K) ⊗ ℚ is the sum of the twists over the characters of K, the rank is 0 over ℚ, ℚ(i),
    ℚ(√−3), ℚ(√3) and ℚ(ζ₁₂). Torsion: E_i(ℚ(ζ₁₂)) ≅ ℤ/4 × ℤ/2, E_ρ(ℚ(ζ₁₂)) ≅ ℤ/3 × ℤ/3.
  - 32a itself (`finrank_point_curve32a`, `Rank32.lean`): the same split descent over
    x(x − 1)(x + 1). This is Fermat's theorem that 1 is not a congruent number.
  - **Rank over every subfield of ℚ(ζ₁₂)** (`RankTwistSum.lean`):
    `finrank_point_eq_add_finrank_quadraticTwist` proves rank E(L) = rank E(K) + rank E^L(K) for
    any quadratic L/K, by Galois descent through TauCeti's `quadraticTwistPointEquiv`. Applied
    twice, E_i and E_ρ have rank 0 over ℚ(i), ℚ(√−3), ℚ(√3) and ℚ(ζ₁₂).
  - Not in Lean: the twisted L-values and the rest of the BSD formula. The general statements
    and the next directions are in `docs/BSD-ALL-GENERA.md`.
