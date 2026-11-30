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

## Status

Not started. Proposed, not yet staged. The order is the main session's call, after B1a/B1b.
