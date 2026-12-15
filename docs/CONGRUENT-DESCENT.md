# Congruent descent: four Genocchi families

Status, 15 December 2026 (STRUCTURES 1.295). Companion files, all in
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
| F4 | `2pq`, `p ≡ q ≡ 5 (8)` | `finrank_point_congruentCurve_eq_zero_of_primes_five_mod_eight` | `not_isCongruentNumber_of_primes_five_mod_eight` | `≡ 4 + 4P₈ (mod 8)` | given `P₈` even |

Here `c(n)` is Tunnell's coefficient (`tunnellCoeff`, `TauTrack/CentralValue32/TunnellAllN.lean`),
and `P₈ = #{x, y, z > 0 : x² + 4y² + 8z² = pq}`. The hypotheses of every theorem are the primality
of `p, q`, their residues modulo `8` and `p ≠ q`; they enter as proofs. `decide` is used only inside
proofs, for identities in the finite rings `ZMod 2`, `ZMod 8` and `ZMod 16`.

Weak BSD is `FormalConjectures.WeakBSD`: the order of vanishing at `s = 1` of every analytic
continuation of `L(E_n, s)` equals the rank. In F1–F3 both sides are `0`. The rank side is the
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

**Theorem 3.1** (`finrank_congruentCurve_eq_zero_of_local`, `CongruentRank.lean:72`). Let `n ≥ 1`.
Suppose every squarefree `d | n` with `QuarticSoluble 0 (−n²) d` is `±1` or `±n`, and every
squarefree `d > 0`, `d | 2n`, with `QuarticSoluble 0 (4n²) d` is `1`. Then `rank E_n(ℚ) = 0`.

*Proof.* Theorem 1.2 with `#S₁ = 4`, `#S₂ = 1` (negative `d` on the `E'_n` side fail at the real
place) gives `2^r · 4 ≤ 4`.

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

So `c(2pq) ≡ 4 + 4P₈ (mod 8)`, `P₈ = #{x, y, z > 0 : x² + 4y² + 8z² = pq}`.

**Computed.** `P₈` is even for all `78` pairs `p < q < 200`, `p ≡ q ≡ 5 (8)` (largest `P₈ = 84`).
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
with the parity of `P₈` as hypothesis
(`weakBSD_congruentCurve_of_primes_five_mod_eight_of_even`, `TunnellPQFive.lean:201`).

## 7. Open points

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
   `Ш[φ] = Ш[φ̂] = 0` in all four families (by hand, not in Lean).
   The Lean statements give the rank bound; a statement about `Ш` needs the Selmer group as a
   subgroup of `ℚ*/ℚ*²` with the torsion image identified, which Proposition 1.1 bounds but does not
   name.
3. **The sign `+1` in the classes `1, 2, 3 (mod 8)`** (`TUNNELL-ALL-N.md` §10, point 2): not
   attempted here.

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
