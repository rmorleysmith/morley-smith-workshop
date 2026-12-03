# The class number formula and BSD: one statement for two groups (3 Dec 2026)

Dedekind's class number formula is the Birch–Swinnerton-Dyer formula for the multiplicative group `𝔾_m`.
Both are cases of the Tamagawa number conjecture of Bloch and Kato (1990): the leading coefficient of an
L-function is the volume of the global points inside the adelic points, broken into a count of
obstructions, a covolume of a lattice, local volumes and torsion.

## 1. The two formulas

- **Dedekind (1877–1894), extending Dirichlet (1839).** For a number field `K` of degree
  `n = r₁ + 2r₂`:
  - `lim_{s→1} (s − 1)ζ_K(s) = 2^{r₁}(2π)^{r₂} h_K R_K / (w_K √|D_K|)`;
  - equivalently, at `s = 0`, the order of vanishing is `r₁ + r₂ − 1` and
    `lim_{s→0} s^{−(r₁+r₂−1)} ζ_K(s) = −h_K R_K / w_K`.
  - The second form is the exact analogue of BSD. The functional equation moves it to `s = 1` and
    produces the archimedean factors and `√|D_K|`.
- **Birch–Swinnerton-Dyer (1965), conjectural.** For an abelian variety `A/ℚ` of rank `r`:
  - `lim_{s→1} L(A, s)/(s − 1)^r = #Ш(A)·Ω_A·R_A·∏_{p|N} c_p / (#A(ℚ)_tors·#Â(ℚ)_tors)`;
  - for an elliptic curve `A = Â`, so the denominator is `(#E(ℚ)_tors)²`.

## 2. The dictionary

| Role | `𝔾_m` over `K` | `A` over `ℚ` |
|---|---|---|
| L-function: Euler product of local counts | `ζ_K(s)` | `L(A, s)` |
| Global points, finitely generated | `O_K^×` | `A(ℚ)` |
| Rank = order of vanishing | `r₁ + r₂ − 1` (Dirichlet's unit theorem), at `s = 0` | `r` (conjectured), at `s = 1` |
| Torsion of the global points | `w_K = #μ_K` | `#A(ℚ)_tors` |
| Torsion of the dual | dual is the character group `ℤ`: torsion-free, factor 1 | `#Â(ℚ)_tors` |
| Regulator: covolume of the lattice | `det(log‖ε_i‖_v)`, logarithmic embedding | `det⟨P_i, P_j⟩`, Néron–Tate height |
| Locally trivial torsors, `H¹` | `h_K = #Pic(O_K) = #H¹(O_K, 𝔾_m)` | `#Ш(A)` |
| Archimedean volume | `2^{r₁}(2π)^{r₂}` against `√|D_K|`, the covolume of `O_K` in `K ⊗ ℝ` | `Ω_A`, volume of `A(ℝ)` for the Néron differential |
| Bad primes | the discriminant `D_K` | Tamagawa numbers `c_p`, `p | N` |

## 3. What each object means

- **The L-function** counts solutions prime by prime (residue fields of `O_K`, points of `A(𝔽_p)`).
  The leading coefficient at the central point records what the local counts say globally.
- **The rank.** Units form a lattice in the trace-zero hyperplane of `ℝ^{r₁+r₂}` (log embedding);
  rational points form a lattice in `A(ℚ) ⊗ ℝ` (heights). The number of independent global solutions
  is the order of the zero.
- **The regulator** is the covolume of that lattice, each measured by its natural size: log absolute
  values for units, the canonical height (itself a sum of local log sizes) for points.
- **The obstruction.** `Pic(O_K)` classifies line bundles on `Spec O_K`, trivial at every prime;
  `Ш(A)` classifies `A`-torsors with points over every `ℚ_p` and `ℝ`. Both count "locally everywhere
  but not globally". `Pic(O_K)` is finite by Minkowski; finiteness of `Ш` is open in general (Tate,
  1974: the L-value is not known to be defined, the group not known to be finite).
- **Torsion** is the finite part of the global points; the class number formula sees it once because
  the dual of `𝔾_m` is torsion-free.
- **Local volumes** (periods, discriminant, `c_p`) normalise the adelic measure.

## 4. Why they are one statement

- Weil (1959–61): the Tamagawa number `τ(G)` of an algebraic group is the volume of `G(K)\G(𝔸_K)`
  for a canonical measure.
- Ono (1961–63): Tamagawa numbers of algebraic tori. For `𝔾_m` the volume computation is the class
  number formula.
- Bloch (1980, *A note on height pairings, Tamagawa numbers, and the Birch and Swinnerton-Dyer
  conjecture*): BSD is equivalent to `τ = 1` for a group extension of an elliptic curve by `𝔾_m`.
- Bloch–Kato (1990): one conjecture for every motive. Weight 0 (`𝔾_m`, Artin motives) contains
  Dedekind's theorem; weight 1 (`H¹` of abelian varieties) is BSD.

## 5. Finite automorphism groups: `w`, and `w^g·g!`

- The `1/w_K` in the formula is a `1/#Aut` weight. The class number formula is a mass formula:
  ideal classes are counted with weight `1/#(units fixing them)`, and the units' torsion is `μ_K`.
- In genus `g` the analogous finite group is the unitary group of `O_K^g` with its standard form:
  `U_g(O_K) = μ_K ≀ S_g`, of order `w_K^g·g!`.
  - `O = ℤ`: `2^g·g!`, the signed permutations (Weyl group of type `B_g`/`C_g`).
  - `O = ℤ[i]`: `4^g·g!` — in Lean for every `g` (`Hub/UnitaryCount.lean`, `ncard_unitary`), the
    stabiliser of `iI_g` in `Sp(2g, ℤ)` and the fibre of `M ↦ (E, 𝒱)`.
  - `O = ℤ[ρ]`: `6^g·g!`, the hexagonal case at `ρ`.
- Wreath product: the `w^g` choose a root of unity in each coordinate, the `g!` permutes coordinates.
  Over a non-maximal or split decomposition the roots of unity act factor by factor; this is the gap the
  genus-three character `ψ` measures (CS-FRAMES §11.11–11.12).
- Siegel's mass formula (1935) for quadratic forms, `Σ 1/#Aut(L)` over a genus, is the statement
  `τ(SO) = 2`: the same Tamagawa volume principle, with `#Aut` playing the role of `w`.

## 6. Where the corpus already sits on this dictionary

- Frames (CS-FRAMES §11): norm-one units of `K = F(i)` are `μ_K` (Kronecker) — the `w`; candidate
  ideals are weighted by class, and `ψ` lives on `Cl(K)/i(Cl(F))` — the `h`.
- Frame counts as coefficients of `ζ_K/ζ_F = L(s, χ_{K/F})` (§11.0) — the L-function side.
- BSD for 11a3, 11a1, 27a3 (S52, S56): rank 0, `L(f,1) = Ω/9` for 27a3, `Ш[2] = Ш[3] = 0` in Lean —
  the elliptic column.
