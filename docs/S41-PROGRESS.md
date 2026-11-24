# S41 progress (Ralph loop; instructions in docs/RALPH-S41.md)

## Stages
| Stage | Status | Files | Commit |
|---|---|---|---|
| 1. Lines on X, NS as Galois rep | **done 24 Nov 2026** | scripts/numerics/fermat_quartic_ns.py | see git log |
| 2. Epstein zeta (Lean) | next | | |
| 3. Hecke characters of K | pending | | |
| 4. Pole counting; T⊗T Euler factors | pending | | |
| 5. Table 109 / 212 / 404 | pending | | |
| 6. Λ², Sp(4) → SO(3,3) | pending | | |
| 7. Rankin–Selberg statements | pending | | |

## Results so far
- Stage 1: the 48 lines span NS (Gram rank 20, intersections tested over 𝔽₁₇ and 𝔽₄₁, identical);
  Gal(ℚ(ζ₈)/ℚ) acts with character (20, 2, −4, 2) = 5·1 ⊕ 3χ₋₄ ⊕ 6χ₈ ⊕ 6χ₋₈, computed from the
  geometry, and equal to the character read off point counts for all 167 primes 3 ≤ p < 1000
  (#X(𝔽_p) − 1 − p² − a_p(η(4z)⁶) = p·t(p)). Runs in ~3 s.

## Reusable components
- `fermat_quartic_ns.py`: exact `rank_and_basis`, `solve` over ℚ; Galois trace on a lattice spanned by
  permuted curves (trace of the permutation in a basis of the span) — reusable for any surface whose NS
  is spanned by Galois-permuted curves.

## Open problems / hard lemmas
- (none yet)

## Library searches
- (none yet)
