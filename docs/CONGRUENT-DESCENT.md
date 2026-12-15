# Congruent descent: four Genocchi families

Status, 15 December 2026 (STRUCTURES 1.295; second round §8–§10, STRUCTURES 1.298).
Companion files, all in
`tau-track/TauTrack/CongruentDescent/`:

- `KernelDescent.lean`: descent through any degree-2 isogeny out of `E_{a,b} : y² = x(x² + ax + b)`
  killing `(0, 0)`; the image of the connecting map is bounded by the locally soluble quartics;
- `RankBound.lean`: the rank bound from the two Selmer groups of the 2-isogeny;
- `LocalObstructions.lean`: four local criteria for `N² = dM⁴ + (b/d)e⁴` (unit, ramified, 2-adic,
  real);
- `CongruentRank.lean`: the bound for `E_n : y² = x³ − n²x`, reduced to local conditions;
- `RankFamilies.lean`, `RankFamiliesPQ.lean`: the four families, rank `0` and not congruent;
- `TernaryCount.lean`, `TunnellFamilies.lean`, `TunnellPQ.lean`, `TunnellPQFive.lean`: Tunnell's
  coefficient by counting;
- `WeakBSDFamilies.lean`, `WeakBSDFamiliesPQ.lean`, `TunnellPQFive.lean`: weak BSD;
- `ClassNumberParity.lean`, `ParityFive.lean`: `h(−8pq) ≡ 4 (mod 8)`, `r₃(2m) = 6·#{x² + 4y² + 8z² = m}`,
  the parity of `P₈` and weak BSD for F4 (§8);
- `ShaDescent.lean`, `ShaFamilies.lean`: `Ш[φ] = Ш[φ̂] = 0` and `Ш[2] = 0` (§9);
- `RootNumber.lean`: the sign of the functional equation of `E_n` for every squarefree `n` (§10);
- `scripts/numerics/congruent_descent_check.py` (exact assertions; `ALL CHECKS PASSED`).

Every statement below is **Lean** (no `sorry`, `axiom` or `native_decide`; `#print axioms` gives
`propext`, `Classical.choice`, `Quot.sound`) unless marked **computed** or **open**.

## 0. The statements

Let `p, q` be primes, `p ≠ q`. The four families (Genocchi 1855, recalled) are

| family | `n` | rank `E_n(ℚ) = 0` | `n` not congruent | `c(n)` | weak BSD |
|---|---|---|---|---|---|
| F1 | `p`, `p ≡ 3 (8)` | `finrank_point_congruentCurve_eq_zero_of_prime_three_mod_eight` | `not_isCongruentNumber_of_prime_three_mod_eight` | `≡ 2 (mod 4)` | `weakBSD_congruentCurve_of_prime_three_mod_eight` |
| F2 | `2p`, `p ≡ 5 (8)` | `finrank_point_congruentCurve_eq_zero_of_prime_five_mod_eight` | `not_isCongruentNumber_two_mul_of_prime_five_mod_eight` | `≡ 2 (mod 4)` | `weakBSD_congruentCurve_of_prime_five_mod_eight` |
| F3 | `pq`, `p ≡ q ≡ 3 (8)` | `finrank_point_congruentCurve_eq_zero_of_primes_three_mod_eight` | `not_isCongruentNumber_of_primes_three_mod_eight` | `≡ 4 (mod 8)` | `weakBSD_congruentCurve_of_primes_three_mod_eight` |
| F4 | `2pq`, `p ≡ q ≡ 5 (8)` | `finrank_point_congruentCurve_eq_zero_of_primes_five_mod_eight` | `not_isCongruentNumber_of_primes_five_mod_eight` | `≡ 4 (mod 8)` | `weakBSD_congruentCurve_of_primes_five_mod_eight` |

Here `c(n)` is Tunnell's coefficient (`tunnellCoeff`, `TauTrack/CentralValue32/TunnellAllN.lean`),
and `P₈ = #{x, y, z > 0 : x² + 4y² + 8z² = pq}`. The hypotheses of every theorem are the primality
of `p, q`, their residues modulo `8` and `p ≠ q`; they enter as proofs. `decide` is used only inside
proofs, for identities in the finite rings `ZMod 2`, `ZMod 8` and `ZMod 16`.

In all four families `Ш(E_n)[φ] = Ш(E'_n)[φ̂] = 0` and `Ш(E_n)[2] = 0`
(`sha_two_congruentCurve_of_prime_three_mod_eight` and its three companions, §9), and the sign of
the functional equation of `E_n` is `+1` (§10).

Weak BSD is `FormalConjectures.WeakBSD`: the order of vanishing at `s = 1` of every analytic
continuation of `L(E_n, s)` equals the rank. In all four families both sides are `0`. The rank side is the
descent (§1–§4); the analytic side is `L(E_n, 1) ≠ 0`, which by Tunnell's formula
(`L_congruentCurve_one_ne_zero_of_tunnellCoeff_ne_zero`) is `c(n) ≠ 0` (§5).

## 1. Descent through a 2-isogeny

Let `E = E_{a,b} : y² = x(x² + ax + b)`, `b ≠ 0`, `a² − 4b ≠ 0`, `T = (0, 0)`, and
`E' = E_{−2a, a²−4b}` the target of `φ : E → E'` with kernel `⟨T⟩` (Tau Ceti's `twoIsogeny`).

**Proposition 1.1** (`natCard_range_kummerMap_dual_le`, `KernelDescent.lean:319`). Let
`ψ : E → W` be any isogeny of degree `2` with `ψ(T) = 0`. The image of the Kummer map of `ψ̂` is
non-empty and has at most `#S` elements, for any finite `S ⊂ ℤ` containing every squarefree
`d | b` for which `N² = dM⁴ + aM²e² + (b/d)e⁴` has a solution with `(M, e) ≠ 0` at every place of
`ℚ`.

The class of a point `(x, y) ≠ T` is `x` modulo squares, and that of `T` is `b`. A point of `E(ℚ)`
with `x = d u²` gives the quartic over `ℚ`, and local solubility at `v` is what the Selmer
condition asks (`mem_selmerGroup_dual_iff`, `:266`). Divisibility `d | b` is
`dvd_of_forall_quartic` (`:118`).

**Theorem 1.2** (`two_pow_finrank_mul_natCard_le`, `RankBound.lean:118`). If moreover `b` is not a
square, then for `S₁` (quartics of `E`, divisors of `b`) and `S₂` (quartics of `E'`, divisors of
`a² − 4b`) as in 1.1,

    2^{rank E(ℚ)} · #E(ℚ)[2] ≤ #S₁ · #S₂.

*Proof.* `φ̂ ∘ φ = [2]`, so `[E(ℚ) : 2E(ℚ)]` divides `[E'(ℚ) : φE(ℚ)] · [E(ℚ) : φ̂E'(ℚ)]`
(`index_range_nsmul_degree_dvd`, `:57`). Each index is the size of the image of a Kummer map
(1.1 for `φ` and for `φ̂`; `φ̂(T') = 0` needs `b` non-square, `pointMap_dual_twoIsogeny_T0`,
`:71`). For a finitely generated abelian group `[A : 2A] = 2^{rank} · #A[2]`
(Tau Ceti's `index_range_nsmul_of_fg`, with Mordell–Weil `Affine.fg_point_of_numberField`).

## 2. Four local criteria

`QuarticSoluble 0 b d` (`LocalObstructions.lean:344`) says that `N² = dM⁴ + (b/d)e⁴` has a
non-trivial solution at every place. Each criterion below refutes it.

| criterion | hypotheses | Lean |
|---|---|---|
| unit at `ℓ` | `b = d ℓ² C₀`; `d` and `C₀` non-squares mod `ℓ` | `not_quarticSoluble_unit` (`:350`) |
| ramified at `ℓ` | `d = ℓA₀`, `b = d ℓ C₀`; `A₀x⁴ + C₀y⁴ = 0` only trivially mod `ℓ` | `not_quarticSoluble_ramified` (`:357`) |
| two | `b = dC`; none of `d`, `C`, `d + C` a square mod `16` | `not_quarticSoluble_two` (`:364`) |
| real | `d < 0 < b` | `not_quarticSoluble_real` (`:371`) |

*Proofs.* A solution over `ℚ_ℓ` scales to a primitive one over `ℤ_ℓ`
(`exists_primitive_of_quartic`, `:59`). Unit case: reduce modulo `ℓ`; `N² ≡ dM⁴` forces `M ≡ 0`,
then `ℓ² | N²`, `ℓ² | dM⁴`, and dividing by `ℓ²` gives `C₀e⁴ ≡ (N/ℓ)²` with `e` a unit. Ramified
case: `ℓ | N`, divide by `ℓ` and reduce. Two: fourth powers are `0` or `1` modulo `16`
(`pow_four_toZModPow_of_isUnit`, `_of_not_isUnit`), and `N²` takes one of the values `d`, `C`,
`d + C` modulo `16`. The anisotropy of `A₀x⁴ + C₀y⁴` over a finite field `K` is checked by one of
three lemmas: `¬IsSquare(−A₀C₀)`; or `A₀C₀ = −c²` with `cA₀`, `−cA₀` non-squares; or
`A₀C₀ = c²` with `2cA₀` a non-square (from `(z + w/z)² = 2w` when `z⁴ = −w²`,
`quartic_trivial_of_mul_eq_sq`, `:249`).

## 3. The congruent number curve

`E_n = E_{0,−n²}` (`congruentCurve_eq_twoTorsionCurveQ`, by `rfl`), `E'_n = E_{0, 4n²}`, and
`E_n(ℚ)[2] = {O, (0,0), (±n, 0)}` has `4` elements.

**Theorem 3.1** (`finrank_congruentCurve_eq_zero_of_local`, `CongruentRank.lean:80`). Let `n ≥ 1`.
Suppose every squarefree `d | n` with `QuarticSoluble 0 (−n²) d` is `±1` or `±n`, and every
squarefree `d > 0`, `d | 2n`, with `QuarticSoluble 0 (4n²) d` is `1`. Then `rank E_n(ℚ) = 0`.

*Proof.* Theorem 1.2 with `#S₁ = 4`, `#S₂ = 1` (negative `d` on the `E'_n` side fail at the real
place) gives `2^r · 4 ≤ 4`.

The two hypotheses together are `CongruentLocal n` (`CongruentRank.lean:72`); the families supply
them as `congruentLocal_of_prime_three_mod_eight` (`RankFamilies.lean:130`),
`congruentLocal_of_prime_five_mod_eight` (`:184`), `congruentLocal_of_primes_three_mod_eight`
(`RankFamiliesPQ.lean:36`) and `congruentLocal_of_primes_five_mod_eight` (`:137`), used again in §9.

The values `±1, ±n` on the `E_n` side are the images of the `2`-torsion; `1` on the `E'_n` side
is the image of `T' = (0, 0)` under the map attached to `φ̂` (`4n²` is a square).

## 4. The four families

For each `d` other than the torsion images, one criterion of §2 applies. The quartics are
`N² = dM⁴ − (n²/d)e⁴` (`E_n`) and `N² = dM⁴ + (4n²/d)e⁴` (`E'_n`).

| family | side | `d` | criterion |
|---|---|---|---|
| F1 `n = p` | `E'` | `2` | unit at `p` (`2` non-square, `p ≡ 3 (8)`) |
| | `E'` | `p`, `2p` | ramified at `p` |
| F2 `n = 2p` | `E` | `±2` | unit at `p` |
| | `E` | `±p` | ramified at `p` |
| | `E'` | `2` | unit at `p` |
| | `E'` | `p` | ramified at `p` |
| | `E'` | `2p` | two |
| F3 `n = pq` | `E` | `±p`, `±q` | two |
| | `E'` | `2` | unit at `p` |
| | `E'` | `p`, `2p`, `pq`, `2pq` | ramified at `p` |
| | `E'` | `q`, `2q` | ramified at `q` |
| F4 `n = 2pq` | `E` | `±2` | unit at `p` |
| | `E` | `±pq` | ramified at `p` |
| | `E` | `±p`, `±2p` | ramified at `p` if `(p/q) = 1` for `±p`, else unit at `q`; the reverse for `±2p` |
| | `E` | `±q`, `±2q` | the same with `p`, `q` exchanged |
| | `E'` | `2` | unit at `p` |
| | `E'` | `pq` | ramified at `p` |
| | `E'` | `p`, `2p`, `q`, `2q` | as on the `E` side |
| | `E'` | `2pq` | two |

The residue facts used are `(2/p) = −1` for `p ≡ 3, 5 (8)`, `(−1/p) = −1` for `p ≡ 3 (4)`,
`(−2/p) = −1` for `p ≡ 5 (8)`, `(−1/p) = 1` for `p ≡ 1 (4)` (Mathlib's
`ZMod.exists_sq_eq_two_iff`, `_neg_one_iff`, `_neg_two_iff`), and in F4 quadratic reciprocity
`(p/q) = (q/p)` (`ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one`), which is why the F4 proof splits
on `(p/q)`. Both values occur (`130 = 2·5·13`, `(5/13) = −1`; `290 = 2·5·29`, `(5/29) = 1`,
**computed**).

Rank `0` gives non-congruence through `isCongruentNumber_iff_finrank_ne_zero`.

## 5. Tunnell's coefficient by counting

For odd `n`, `2c(n) = 2#{x² + 2y² + 32z² = n} − #{x² + 2y² + 8z² = n}`; for `n = 2m`, the same
with `x² + 4y² + …` and `m` (`two_mul_coeff_tunnellSeries`).

**Counting by signs.** If every solution of `x² + ky² + cz² = m` has `x ≠ 0`, the solution count is
`4Z + 4Y_c + 8P_c`, with `Z = #{x, y > 0 : x² + ky² = m}`, `Y_c = #{x, z > 0 : x² + cz² = m}` and
`P_c` the positive solutions (`ncard_ternary_eq'`, `TunnellPQ.lean:36`; when also `y ≠ 0` always,
`ncard_ternary_eq`, `TernaryCount.lean:121`).

**F1, F2** (`TunnellFamilies.lean:69`, `:95`). For `m = p` and `c = 8, 32`, `x, y ≠ 0` modulo `8`,
so `c ≡ 2Z (mod 4)`. `Z = 1`: existence by Thue's pigeonhole for `x² + 2y²`
(`exists_sq_add_two_sq`, `TernaryCount.lean:222`) and Fermat for `x² + 4y²`
(`exists_sq_add_four_sq`, `:294`); uniqueness by Euler's identity (`eq_of_sq_add_mul_sq`, `:179`).
So `c(p) ≡ c(2p) ≡ 2 (mod 4)`.

**F3** (`tunnellCoeff_mod_eight_of_primes_three_mod_eight`, `TunnellPQ.lean:381`). Here
`pq ≡ 1 (mod 8)`, so `y` is even in every solution and `y = 0` occurs. Counting gives
`c(pq) = 4Y₃₂ + 8P₃₂ − 4P₈` after `Y₈ = Z` (`ncard_eight_eq_ncard_two`, `(x, z) ↦ (x, 2z)`).

- `P₈` is even (`even_ncard_eight_of_primes`, `:341`): `(x, y, z) ↦ (x, 2z, y/2)` is an involution
  of the positive solutions of `x² + 2y² + 8z² = pq`. A fixed point has `y = 2z`, so
  `pq = x² + (4z)²`, impossible for `p ≡ 3 (mod 4)`, `p² ∤ pq`.
- `Y₃₂ = 1` (`ncard_thirtytwo_eq_one`, `:297`). Write `p = a² + 2b²`, `q = c² + 2d²`; all four are
  odd. Every positive `x² + 2y² = pq` has `y ∈ {ad + bc, |ad − bc|}`
  (`y_eq_of_sq_add_mul_sq_mul`, `:203`: if `p | ya − εxb` then
  `(xa + 2εyb, ya − εxb)/p` represents `q`, and the representation of `q` is unique). Both values
  occur, through `(ac ∓ 2bd)² + 2(ad ± bc)² = pq`. Since `ad + bc ≡ ad − bc + 2 (mod 4)` with both
  even, exactly one of them is divisible by `4`.

So `c(pq) ≡ 4 (mod 8)`.

**F4** (`tunnellCoeff_two_mul_mod_eight_of_primes_five_mod_eight`, `TunnellPQFive.lean:121`). For
`m = pq ≡ 1 (mod 8)`, `c(2pq) = 2Z − 2Y₈ + 4Y₃₂ + 8P₃₂ − 4P₈`, and

- `Y₈ = Y₃₂ = 0`: `(−2/p) = −1`, so `p | x² + 2(kz)²` forces `p | x`, `p | kz`, and `p² | pq`;
- `Z = 2` (`ncard_four_eq_two`, `:77`): with `p = a² + 4b²`, `q = c² + 4d²`, the positive
  representations of `pq` by `x² + 4y²` are exactly `(|ac − 4bd|, ad + bc)` and
  `(|ac + 4bd|, |ad − bc|)`.

So `c(2pq) ≡ 4 + 4P₈ (mod 8)`, `P₈ = #{x, y, z > 0 : x² + 4y² + 8z² = pq}`, and `P₈` is even by
§8, so `c(2pq) ≡ 4 (mod 8)`.

**Computed** (before §8). `P₈` is even for all `78` pairs `p < q < 200`, `p ≡ q ≡ 5 (8)` (largest `P₈ = 84`).
The F3 involution has no analogue here: `y = 2w` turns the form into `x² + 16w² + 8z²`, and the
binary part `z² + 2w²` has only the automorphisms `±1`; the pairings in the data
(`185 = 3² + 4·6² + 8·2² = 7² + 4·4² + 8·3²`) come from reflections whose integrality depends on
`p` (for `p = 5`, the reflection in `(4, −2, 1)`, of norm `40 = 8·5`).

## 6. Weak BSD

**Theorem 6.1** (`weakBSD_congruentCurve_of_tunnellCoeff_ne_zero`, `WeakBSDFamilies.lean:27`). For
squarefree `n ≥ 1`, `rank E_n(ℚ) = 0` and `c(n) ≠ 0` give `FormalConjectures.WeakBSD` for `E_n`.

*Proof.* `L(E_n, s)` continues to `ℂ` (`exists_isContinuationOn_univ_congruentCurve_of_squarefree`);
every continuation is analytic at `1` with value `c(n)²ϖ/(κ√n) ≠ 0`, so its order there is `0`
(`weakBSD_of_analyticOrderAt_eq_finrank`, `TauTrack/BSDBridge`).

Applied to F1, F2 (`WeakBSDFamilies.lean:39`, `:47`), F3 (`WeakBSDFamiliesPQ.lean:23`), and to F4
(`weakBSD_congruentCurve_of_primes_five_mod_eight`, `ParityFive.lean:323`, through
`weakBSD_congruentCurve_of_primes_five_mod_eight_of_even`, `TunnellPQFive.lean:201`, and the parity
of §8).

## 7. Points left open by the first round

All three are settled in the second round: point 1 in §8, point 2 in §9, point 3 in §10. The text
of the first round is kept.

1. **The parity of `P₈` in F4.** For primes `p ≡ q ≡ 5 (mod 8)`, `p ≠ q`:
   `Even #{x, y, z > 0 : x² + 4y² + 8z² = pq}`. With it, `c(2pq) ≡ 4 (mod 8)` and weak BSD for
   `E_{2pq}` follow by the theorems above. The statement is of genus-theory type: the number of
   representations of `pq` by `x² + 4y² + 8z²` modulo `16`. In all four families the 2-Selmer
   groups are as small as possible (point 2), and F1–F3 give `c(n)/2^{k}` odd, `k` the number of
   odd prime factors of `n`; F4 asks for the same with `k = 2`. Results on the 2-adic valuation of
   `L(E_n, 1)` when the 2-Selmer group is minimal are due to Tian, Yuan and Zhang (2017,
   recalled). A route inside the corpus
   is the order `U` of `TunnellClassesOrders.lean`, where `2c(m) = #emb₀ − #emb₂` counts
   embeddings, and an involution on embeddings would replace the missing one on `P₈`.
   A second route: since `Y₈ = 0`, `x` is odd and `x² + (2y)² = pq − 8z²`, so
   `P₈ = ½ Σ_{z ≥ 1} r′(pq − 8z²)` with `r′(m) = Σ_{d ∣ m} χ₋₄(d)`, the number of ideals of norm `m` in `ℤ[i]`.
   The parity of `P₈` is then a statement about `Σ_z r′(pq − 8z²)` modulo 4. Computed again by the
   reviewer: `P₈` is even, and the formula holds, for all 253 pairs `p < q < 450`.
2. **`Ш(E_n)[φ]` and `Ш(E_n)[φ̂]`.** The sets `S₁ = {±1, ±n}`, `S₂ = {1}` of §4 are exactly the
   images of the `2`-torsion, so the two Selmer groups equal those images and
   `Ш[φ] = Ш[φ̂] = 0` in all four families. Now in Lean (§9).
3. **The sign `+1` in the classes `1, 2, 3 (mod 8)`** (`TUNNELL-ALL-N.md` §10, point 2). Now in
   Lean (§10).

## 8. The parity of `P₈` in F4

The F3 involution has no analogue in F4 (§5), and the parity comes instead from the class group of
`K = ℚ(√−2pq)`, discriminant `−8pq`, through Gauss's theorem on three squares.

**Theorem 8.1** (`card_classGroup_mod_eight_of_primes_five_mod_eight`, `ClassNumberParity.lean:120`).
For distinct primes `p ≡ q ≡ 5 (mod 8)`, `h(−8pq) ≡ 4 (mod 8)`.

*Proof.* The prime discriminants of `−8pq` are `−8, p, q` (`primeDiscrsOf_eq_of_primes`, `:93`), so
`#Cl(K)[2] = 4` (`card_clK_two_torsion`, `GrossGenusTheory.lean`), and a class is a square exactly
when the three genus characters `χ₋₈, χ_p, χ_q` are trivial on it
(`isSquare_iff_forall_genusChar_eq_one`). On an ideal prime to the character's prime, `χ_P` is
`χ_P(N𝔞)` (`genusChar_mk0_eq_chiD`). Let `a`, `b` be the classes of the ramified primes above `2`
and `p`; `a² = b² = 1`. Then `χ_p(a) = χ_p(2) = −1` and `χ_q(a) = −1` since `p, q ≡ 5 (mod 8)`; the
product of the three characters is trivial (`prod_genusCharClassGroup_singleton_eq_one`), so
`χ₋₈(a) = 1`; and `χ₋₈(b) = (−8/p) = (−2/p) = −1`, so `χ₋₈(ab) = −1`. Thus `a`, `b`, `ab` are not
squares, `Cl(K)[2] = {1, a, b, ab}`, and `Cl(K)[2] ∩ Cl(K)² = 1`. A finite abelian group with
`#G[2] = 4` and `G[2] ∩ G² = 1` has `#G ≡ 4 (mod 8)` (`card_mod_eight_eq_four_of_twoTorsion`,
`:43`): `#G = #G[2] · #G²`, and an element of order `2` in `G²` would lie in `G[2] ∩ G²`.

This is Rédei's criterion for the `4`-rank in the case at hand (Rédei 1934, recalled).

**Theorem 8.2** (`card_vec3_eq_twelve_mul_classNumber`, `ClassNumberParity.lean:275`). For
`N > 1`, `N ≡ 1, 2 (mod 4)` with `−4N` a fundamental discriminant, `r₃(N) = 12 h(−4N)`.

*Proof.* The corpus has Gauss's formula `r₃(N) = 12(H(4N) − 2H(N))` in Hurwitz class numbers
(`S73.LegendreThreeSquares.gauss'`), `H(N) = 0` for `N ≡ 1, 2 (mod 4)`, `H` at a fundamental
discriminant as twice the number of reduced forms over `w`, and the class number as the number
of reduced forms (`classNumber_eq_card_primitiveReducedForms_of_discr_eq`). With Theorem 8.1,
`r₃(2pq) ≡ 48 (mod 96)` (`card_vec3_two_mul_mod_ninetysix`, `:305`).

**Theorem 8.3** (`card_vec3_two_mul_eq`, `ParityFive.lean:228`). For `m ≡ 1 (mod 8)`,
`r₃(2m) = 6 · #{x² + 4y² + 8z² = m}`.

*Proof.* Three substitutions. A solution of `u² + v² + w² = 2m` has exactly one even coordinate
(squares are `0, 4` or `1` modulo `8`), and swaps exchange the three positions, so
`r₃(2m) = 3 · #{u, v odd}` (`ncard_sum_three_sq_eq_three_mul`, `:85`). The map
`(a, b, c) ↦ (a + b, a − b, 2c)` is a bijection from `a² + b² + 2c² = m` onto the solutions with
`u, v` odd (`ncard_odd_odd_eq`, `:140`). In `a² + b² + 2c² = m` exactly one of `a, b` is odd, and for
odd `a` both `b` and `c` are even, since `m ≡ 1 (mod 8)`; so the count is `2 · #{x² + 4y² + 8z² = m}`
(`ncard_one_one_two_eq`, `:174`).

**Theorem 8.4** (`even_ncard_eight_of_primes_five_mod_eight`, `ParityFive.lean:301`). For distinct
primes `p ≡ q ≡ 5 (mod 8)`, `P₈ = #{x, y, z > 0 : x² + 4y² + 8z² = pq}` is even.

*Proof.* The count of §5 with `Z = 2`, `Y₈ = 0` gives `#{x² + 4y² + 8z² = pq} = 8 + 8P₈`
(`ncard_ternary_four_eight_of_primes_five_mod_eight`, `:247`). By 8.2 and 8.3,
`6(8 + 8P₈) = 12 h(−8pq)`, so `h(−8pq) = 4 + 4P₈`, and Theorem 8.1 gives `P₈` even.

**Corollary 8.5.** `c(2pq) ≡ 4 (mod 8)` (`tunnellCoeff_two_mul_ne_zero_of_primes_five_mod_eight`,
`:315`, records `c(2pq) ≠ 0`), and `E_{2pq}` satisfies weak BSD
(`weakBSD_congruentCurve_of_primes_five_mod_eight`, `:323`). The hypotheses are the primality of
`p, q`, `p % 8 = 5`, `q % 8 = 5` and `p ≠ q`.

Combining 8.2 and 8.3, `#{x² + 4y² + 8z² = m} = 2h(−8m)` for squarefree `m ≡ 1 (mod 8)`; with the
sign count `4Z + 4Y₈ + 8P₈` of §5, `P₈` is even exactly when `h(−8m) ≡ 2Z + 2Y₈ (mod 8)`. In F4,
`Z = 2`, `Y₈ = 0`, and the condition is the vanishing `4`-rank of 8.1. **Computed** (`congruent_descent_check.py`): for all `500` values
`m ≡ 1 (mod 8)` below `4000`, Theorem 8.3 holds; for the `78` F4 pairs `p < q < 200`,
`h(−8pq) ≡ 4 (mod 8)`, `r₃(2pq) = 12h` and `#{x² + 4y² + 8z² = pq} = 2h = 8 + 8P₈`. Beyond F4,
for the `1209` squarefree `m ≡ 1 (mod 8)` below `12000`,
`P₈(m) ≡ #{x, y > 0 : x² + 64y² = m} + [m = pq, p ≡ q ≡ 3 or p ≡ q ≡ 5 (mod 8)] (mod 2)`; for a prime
`m ≡ 1 (mod 8)` the right side is odd exactly when `2` is a fourth power modulo `m` (Gauss's
criterion `m = x² + 64y²`, recalled).

## 9. `Ш[φ]`, `Ш[φ̂]` and `Ш[2]`

Tau Ceti defines the Selmer group `Sel_φ` and `Ш(E)[φ]` for an isogeny `φ` and a choice `τ` of
embeddings `ℚ̄ → ℚ̄_v` at every place, with the exact sequence
`0 → E'(ℚ)/φE(ℚ) → Sel_φ → Ш(E)[φ] → 0` (`kummerSelmerMap_injective`,
`exact_kummerSelmerMap_selmerShaMap`, `selmerShaMap_surjective`).

**Proposition 9.1** (`finite_selmerGroup_dual_of_quartic`, `ShaDescent.lean:70`). In the setting
of Proposition 1.1, `Sel_ψ̂` is finite of order at most `#S`: every Selmer class has a squarefree
representative `d ∈ S`.

**Theorem 9.2** (`shafarevichTateGroupKer_twoIsogeny_eq_bot`, `ShaDescent.lean:154`). Let
`E = E_{a,b}`, `b` not a square, `φ = twoIsogeny a b`. If the bound of Theorem 1.2 is attained,
`#S₁ · #S₂ ≤ 2^{rank E(ℚ)} · #E(ℚ)[2]`, then `Ш(E)[φ] = 0` and `Ш(E')[φ̂] = 0` for every `τ`.

*Proof.* Equality forces both Kummer images to have the sizes `#S₂` and `#S₁` of their bounds, so by
9.1 they fill the Selmer groups (`shafarevichTateGroupKer_dual_eq_bot`, `:115`), and the exact
sequence gives `Ш = 0`.

**Proposition 9.3** (`eq_zero_of_two_nsmul_of_shafarevichTateGroupKer`, `ShaDescent.lean:41`). For
`φ` of degree `2` with `Ш(E)[φ] = Ш(E')[φ̂] = 0`, `Ш(E)[2] = 0`: if `2c = 0` then
`φ̂(φ(c)) = 0`, so `φ(c) = 0`, so `c = 0`.

**Theorem 9.4** (`ShaFamilies.lean`). For `n ≥ 1` with `CongruentLocal n`, `Ш(E_n)[φ] = 0` and
`Ш(E'_n)[φ̂] = 0` (`shafarevichTateGroupKer_congruentCurve_eq_bot`, `:41`) and `Ш(E_n)[2] = 0`, for
every `τ` (`shafarevichTateGroup_congruentCurve_two_eq_zero_of_local`, `:96`) and for Tau Ceti's
`sha` (`sha_congruentCurve_two_eq_zero_of_local`, `:107`). In the four families:

| family | Lean |
|---|---|
| F1 | `sha_two_congruentCurve_of_prime_three_mod_eight` (`:117`) |
| F2 | `sha_two_congruentCurve_of_prime_five_mod_eight` (`:122`) |
| F3 | `sha_two_congruentCurve_of_primes_three_mod_eight` (`:128`) |
| F4 | `sha_two_congruentCurve_of_primes_five_mod_eight` (`:135`) |

each stating `∀ c ∈ (congruentCurve n).sha, 2 • c = 0 → c = 0`. *Proof.* In Theorem 3.1,
`#S₁ · #S₂ = 4 = 2⁰ · #E_n(ℚ)[2]`, so Theorem 9.2 applies with rank `0`.

## 10. The sign of the functional equation

**Theorem 10.1** (`exists_cuspForm_congruentCurve_functional_equation`, `RootNumber.lean:181`). For
squarefree `n` there is a cusp form `f` of weight `2` on `Γ₁(M)`, `M = 32n²` (`n` odd) or `16n²`
(`n` even), whose `q`-expansion coefficients are those of `L(E_n, s)`, with
`Λ(2 − s) = ε Λ(s)` for all `s`, where `Λ(s) = M^{s/2}(2π)^{−s}Γ(s)L(f, s)`
(`CuspForm.frickeCompletedL`) and `ε = +1` for `n ≡ 1, 2, 3 (mod 8)`, `ε = −1` for
`n ≡ 5, 6, 7 (mod 8)`. The classes `1, 2, 3` alone: `exists_cuspForm_congruentCurve_functional_equation_plus`
(`:248`), `Λ(2 − s) = Λ(s)`.

*Proof.* `f` is a quadratic twist with a character prime to the level, so Birch's lemma
(`FrickeLevel.twistForm_functional_equation`) gives the sign `−c₀ψ(−N)/N`, with `c₀` the Fricke
eigenvalue of the form twisted. For odd `n`, `f = f₃₂ ⊗ χ_D`, `D = ±n ≡ 1 (mod 4)`, `c₀ = −32`, sign
`χ_D(−2)` (`twistChiD_eta32_functional_equation`, `:54`). For `n = 2m`, `f = g ⊗ χ_D` with
`g = f₃₂ ⊗ χ₈` of level `64`, `D = ±m ≡ 1 (mod 4)`, `c₀ = −64`, sign `χ_D(−1)`
(`twist_gForm_functional_equation`, `:74`; the coefficients
`a_k(E_{2m}) = χ_m(k)χ₈(k)a_k(E₁)`, `congruentCurve_two_mul_LFunction_eq_of_pos`, `:95`). The values
of `χ_D(−2)` and `χ_D(−1)` by `n mod 8` give `ε`.

`TunnellAllN.lean` uses the sign `−1` in the classes `5, 6, 7` (a central zero); Theorem 10.1
gives both signs in one statement. **Computed** (`congruent_descent_check.py`): PARI's root number
of `E_n` is `ε(n)` and its conductor is `M` for the `243` squarefree `n < 400`.

## 11. What remains

1. **Beyond Genocchi's families.** The descent bound, the `Ш[2]` statement and the root number
   are general (Theorems 1.2, 9.2, 10.1); the families enter only through the local facts of §4
   and the counts of §5 and §8. The class-group route of §8 reads the parity of `P₈(m)` for every
   squarefree `m ≡ 1 (mod 8)` as `h(−8m) mod 8` against `Z` and `Y₈`; the computed law at the end
   of §8 suggests the general statement.
   For the rank side, the general rule is Monsky's matrix (STRUCTURES 1.301, task T015). For
   `n ≡ 3 (mod 8)` with three or more primes, it needs the full 2-descent: for `n = 3·19·43`, the
   isogeny of §1 leaves `Ш(E'_n)[2] ≅ (ℤ/2)²`.
2. **`Ш` beyond `2`.** For the four families `Ш(E_n)[2] = 0`; the finiteness of `Ш(E_n)`
   (Rubin 1987 for curves with complex multiplication, or Kolyvagin 1988, from `L(E_n, 1) ≠ 0`, recalled) and the BSD formula for its order are not
   proved in this folder.

## 12. Monsky's matrix and Iskra's family (STRUCTURES 1.301, task T015)

For squarefree `n` with odd part `p₁ ⋯ p_k`, Monsky's matrix `M_n ∈ M_{2k}(𝔽₂)` (`MonskyMatrix.lean`) bounds the
2-Selmer group: `#Sel₂(E_n) ≤ 2^{2 + 2k − rank M_n}` (`natCard_selmerGroup_le_pow`).

- The proof is the full 2-descent. It uses the coordinates `(x + n, x − n)` for odd `n` and `(x, x + n)` for even `n`, the two characters of `E[2]` (Tau Ceti's `twoTorsionCharacter`), and local insolubility at `∞`, at the `p_i` and at `2` (`FullDescentLocal.lean`).
- At each `p_i`, two rows of `M_n` vanish on the class of a locally soluble element (`MonskyRows.lean`).
- Normalisation by the four rational 2-torsion points then gives an injection `Sel₂ → Option (Fin 3) × ker M_n` (`MonskyDescent.lean`).

**Theorem 12.1** (`monsky_criterion`). If `det M_n ≠ 0`, then `E_n` has rank `0`, `n` is not congruent and
`Ш(E_n)[2] = 0`.

**Theorem 12.2** (`iskra_criterion`, `Iskra.lean`). If `p₁, …, p_k ≡ 3 (mod 8)` are distinct with `(p_j/p_i) = −1`
for `j < i`, the conclusions of 12.1 hold for `n = p₁ ⋯ p_k`, for every `k`. Here `D₂ = 1` and `D₋₂ = 0`, and reciprocity makes
the Rédei block `A` lower triangular. Then `det M_n = det(A² + A + 1) = 1` (`MonskyIskra.lean`). The instance
`iskra_2451` (`n = 3·19·43`) lies beyond §1. On the isogenous curve, `Ш(E'_n)[2] ≅ (ℤ/2)²`, so the bound of
Theorem 1.2 is `rank ≤ 2`.

**Theorem 12.3** (`monskyCorank_mod_two_eq_zero_iff`, `MonskyParity.lean`). `2k − rank M_n` is even exactly for
`n ≡ 1, 2, 3 (mod 8)`. Monsky's equality `dim Sel₂ = 2 + 2k − rank M_n` (checked for 606 `n < 1000`,
`scripts/monsky_matrix_check.py`) is not formalised. Together with it, 12.3 and §10 would give
`(−1)^{dim Sel₂(E_n) − 2} = ε(E_n)` for every squarefree `n`.

Genocchi's families are instances (`MonskyGenocchi.lean`): the matrices of `p`, `2p`, `pq` and `2pq` are invertible
under his congruences.

## References (recalled)

- A. Genocchi, *Note analitiche sopra tre scritti*, Annali di Scienze Matematiche e Fisiche (1855):
  primes `p ≡ 3 (mod 8)` and the families F2–F4 are not congruent.
- J. W. S. Cassels, *Lectures on Elliptic Curves* (1991), and J. H. Silverman, *The
  Arithmetic of Elliptic Curves*, X.4: descent via 2-isogeny, the quartics `N² = dM⁴ + aM²e² + (b/d)e⁴`.
- J. B. Tunnell, *A classical Diophantine problem and modular forms of weight 3/2*, Invent. Math.
  72 (1983): `c(n)` and `L(E_n, 1)`.
- P. Monsky, *Mock Heegner points and congruent numbers*, Math. Z. 204 (1990): the 2-Selmer rank of
  `E_n` by matrices over `𝔽₂`.
- Y. Tian, X. Yuan, S.-W. Zhang, *Genus periods, genus points and congruent number problem*, Asian J.
  Math. 21 (2017): the 2-adic valuation of `L(E_n, 1)` when the 2-Selmer group is minimal.
- C. F. Gauss, *Disquisitiones Arithmeticae* (1801), art. 291–292: representations by three
  squares and class numbers; the criterion `p = x² + 64y²` for `2` a biquadratic residue is in his
  *Theoria residuorum biquadraticorum* (1828).
- L. Rédei, *Arithmetischer Beweis des Satzes über die Anzahl der durch vier teilbaren Invarianten
  der absoluten Klassengruppe im quadratischen Zahlkörper*, J. reine angew. Math. 171 (1934): the
  `4`-rank of the class group.
