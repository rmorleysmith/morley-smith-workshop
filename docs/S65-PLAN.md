# S65: the local factors of the singular series of `E⁽²⁾_k` by primes, and Siegel–Weil at weight 4

(Title corrected 2 Dec 2026, review F6: the global formula `A(T) = c_k det T^{k−3/2} Σ_a S_T(a)a^{−k}`,
stages F5–F6, is not in Lean; Lean has the local factors and the singular coefficients.)

Owner, 30 Nov 2026: generalised rules for higher genus; Fourier first, then Siegel–Weil; arithmetic
functions anchored by the primes to climb the tower; afterwards back to the Hodge structures and the
monodromy of the four curves.

The object is S62's `E⁽²⁾_k = ½ Σ_p ⟨p, π(Z)⟩^{−k}` (`siegelEisenstein2`, `S62/SiegelEisenstein.lean`),
with `⟨p, π(Z)⟩ = a(zw − τ²) + bz + cw + d − 2xτ`, `ad − bc = −x²`. Write `A(n, r, m)` for the
coefficient of `e(nz + rτ + mw)` (the corpus's `coeff₂`), `T = (n r/2; r/2 m)`, `N = 4nm − r² = 4 det T`.

## The mechanism in one line

Split the Plücker points by `a = det C`:

* `a = 0`: the boundary Lagrangians. They give the singular coefficients (`det T = 0`), and these
  are the coefficients of `E_k` along `Φ` (S62: `Φ E⁽²⁾_k = E_k`).
* `a ≠ 0`: `⟨p, π(Z)⟩ = a · det(Z + S)` with `S = (1/a)(c x; x b)` symmetric rational. Shifting `S`
  by integral `N` and reducing `(b, c, x)` modulo `a`:

  `A(T) = c_k det(T)^{k−3/2} · Σ_{a ≥ 1} S_T(a) a^{−k}`,
  `S_T(a) = Σ_{(b,c,x) mod a, a ∣ bc − x², primitive} e((mb + nc + rx)/a)`.

`S_T` is multiplicative (Chinese remainder theorem), so the singular series is an Euler product of local
polynomials. This is the "climb by primes": the global coefficient is an archimedean factor times one
polynomial per prime.

**The Veronese step.** The cone `bc = x²` mod `p` is the image of `(s, t) ↦ (s², t², st)`, and
`mb + nc + rx` pulls back to the binary form `q_T(s, t) = ms² + nt² + rst`. So

  `S_T(p) = (1/(p − 1)) Σ_{λ ≠ 0} Σ_{(s,t) ≠ 0} e(λ q_T(s, t)/p) = χ_{−N}(p) p − 1`   (`p ∤ 2N`):

the genus-two local factor counts the zeros of the genus-one object `T` modulo `p`. The tower rule is
that the degree-`n` factor at `p` is a local density of `T` (an `n`-ary form), and Katsurada's recursion
(1999) goes from degree `n − 1` to degree `n`.

## The formulas (checked by `scripts/numerics/siegel_eisenstein_fourier.py`, 30 Nov 2026)

* **Local polynomial (Kaufhold's shape).** With `−N = D f²`, `D` fundamental, `α = v_p(n, r, m)`,
  `β = v_p(f)`, `χ = χ_D(p)`:
  `L_p(T, X) = Σ_j S_T(p^j) X^j = (1 − X)(1 − p²X²)/(1 − χpX) · F_p(T, X)`,
  `F_p(T, X) = Σ_{i ≤ α} (p²X)^i [Σ_{j ≤ β−i} (p³X²)^j − χpX Σ_{j ≤ β−i−1} (p³X²)^j]`.
  For primitive `T`: `F_p(T, p^{−3}X^{−1}) = (p^{3/2}X)^{−2β} F_p(T, X)`.
* **Genus-one rung.** `Σ_j c_{p^j}(n) X^j = (1 − X) Σ_{i ≤ v_p(n)} (pX)^i` (Ramanujan sums), giving
  `σ_{k−1}(n)` and `E_k`.
* **Archimedean factor.** `c_k = (2π)^{2k}(−1)^k / (2√π Γ(k) Γ(k − ½))`, Siegel's integral
  `∫_{Sym₂(ℝ)} det(X + iY)^{−k} e(−tr T(X + iY)) dX = c_k det T^{k−3/2}` for `T > 0`.
* **Maass's form.** The product is
  `A(T) = 2/(ζ(1 − k)ζ(3 − 2k)) Σ_{d ∣ (n, r, m)} d^{k−1} H(k − 1, N/d²)` with Cohen's `H`.
* **Siegel–Weil at `k = 4`.** These numbers are the `E₈` representation numbers (13440 at `(1, 1, 1)`,
  30240 at `(1, 0, 1)`), all `n, m ≤ 2`.
* **Garrett sum rule.** `Σ_r A(n, r, m) = e_k(n)e_k(m)` at `k = 8, 10`; at `k = 12` the defect is
  `C τ(n)τ(m)` with one constant `C = 19971753984000/37092156523`.

## Stages

| Stage | Content | Size |
|---|---|---|
| F0 | The script above | done 30 Nov 2026 |
| F1 | Lean: `a ≠ 0` ⇒ `⟨p, π(Z)⟩ = a det(Z + S_p)`; the Plücker points with given `a ≠ 0` are exactly the primitive `(b, c, x)` with `a ∣ bc − x²` | **done 30 Nov 2026** (`S65/PluckerRankTwo.lean`: `Lfun_eq_det`, `rankTwoEquiv`, `rankTwoData_shift`) |
| F2 | Lean: `S_T(a)` as an arithmetic function; invariance under shifts and units; multiplicativity by CRT | **done 30 Nov 2026** (`S65/PluckerSingularSeries.lean`: `plCond_shift`, `plCond_unit`, `plCond_mul`, `plSum_mul`; `mem_rankTwoData_iff` ties `plCond` to the Plücker points) |
| F3 | Lean: the Veronese step and `S_T(p) = χ_{−N}(p)p − 1` for `p ∤ 2N`; `S_T(p^j)` for `j ≥ 2` at good `p` | **done 30 Nov 2026** (`veronese_bijective`, `plSum_prime_veronese`: `S_T(p) = p N_p(T) − (p + 1)` for all `T`, `p`; `plSum_prime`: `χ_p(r² − 4nm)p − 1` for odd `p`, `T ≢ 0`; `S65/PluckerPrimePowers.lean`: the climbing identity `plSum_climb` for all `T`, `p`; Hensel `hensSum_eq_zero`; `S_T(p²) = −χp`, `S_T(p^{j≥3}) = 0` at `p ∤ Δ`; Euler product `plSumN_euler`; `S_T = μ ⋆ (μ²χ_Δ id)` in Mathlib's Dirichlet algebra, `plSumN_eq_moebius_mul`). Account: `docs/S65-TOWER-NOTE.md` |
| F4 | Lean: the Garrett sum rule `Σ_r A(n, r, m) = e_k(n)e_k(m) + Σ_F c_F a_F(n)a_F(m)`; the singular coefficients from `Φ` and the `GL₂(ℤ)` law | **done 30 Nov 2026** (`S65/GarrettSumRule.lean`: `sum_coeff₂_eq_of_restrict` for every degree-two form; `S65/SiegelEisensteinCoeff.lean`: `coeff₂_siegelEisenstein2_singular`, `garrett_sum_rule`, `garrett_sum_rule_of_lt_twelve`) |
| F5 | Lean: the `a ≠ 0` part as `Σ_a a^{−k} Σ_S Σ_N det(Z + S + N)^{−k}`; Fourier coefficients supported on `T > 0`; `det T^{k−3/2}` by `GL₂(ℝ)` equivariance | large |
| F6 | Lean: Siegel's constant `c_k` (Lipschitz in `x₁`, Gaussian in `x₁₂`, Lipschitz of exponent `k − ½` in `x₂`) | large |
| F7 | Kaufhold's polynomial at bad primes; Maass's form through Cohen's `H`. Two lattice moves (script `siegel_bad_prime_moves.py`, K1–K4): sublattice `L(T[g]) = p³X²L(T) + (1 − X)(1 − p²X²)`, content `L(pT) = p²X L(T) + L(T[g])`; from the good and ramified bases they give Kaufhold, and at `X = p^{−k}` Cohen's conductor recursion (`docs/S65-TOWER-NOTE.md` §2a) | M1 **done 30 Nov 2026** (`S65/PluckerSublattice.lean`: `plSum_eq_uSum`, `uSum_eq_uPar`, `sum_xunit_eq_zero`, `uPar_sublattice`, `plSum_sublattice`, every prime). M2 **done** (`S65/PluckerContent.lean`: `hensSum_eq_gPar`, `gPar_content`, `hensSum_content`, `zSum_content`, `plSum_content`, every prime). Root count **done** (`S65/PluckerRootCount.lean`: `uPar_rootCount`, `plSum_rootCount`: `L_p(T, X) = (1 − X)(1 − pX) Σ_K N_T(p^K)(pX)^K` for `p ∤ n`, every prime; `rootCount_eq_sqrtCount` at odd `p`; ramified base `plSum_ramified`; script K5). Kaufhold and Cohen **done 30 Nov 2026** (`S65/KaufholdCohen.lean`: `kaufhold`, `(1 − χpX)L_p(T, X) = (1 − X)(1 − p²X²)F_{α,β+α}` for every `T` at odd `p`; `kaufG_eq` Kaufhold's closed form; `cohen_G`, `cohen_F` at `X = p^{−k}`: `σ_{2k−3}` and Maass's divisor sum; content tower, swap, base by the root count). Open: `p = 2` |
| T1 | Lean: the genus-`n` Veronese: rank-one symmetric matrices over `𝔽_p` are `λvvᵗ`, `S^{(n)}_T(p) = p #Q_T(𝔽_p) − #ℙ^{n−1}(𝔽_p)` in every degree (`docs/S65-TOWER-NOTE.md` §4; script P3 checks `n = 2, 3, 4` against Katsurada) | **done 30 Nov 2026** (`S65/GenusVeronese.lean`: `rank_eq_one_iff_of_isSymm`, `card_veronese_fibre`, `genus_prime_rule`; Gauss-sum closed form `genus_prime_rule_diag`; genus two `plSum_eq_rankOne`) |
| T2 | Lean: degree-`n` prime powers at good `p`: Hensel along the congruence tangent, one level down, every power collapses to the prime; `ν(S/p) = p^{rank}`; `c_j` = rank-`j` sums, `c_j = 0` for `j > n`, factor `1 − X` (script `siegel_degree_n_collapse.py`) | **done 30 Nov 2026** (`S65/GenusClimb.lean`: `hensel_sum`, `sum_red_zero`, `siegelW_collapse`, `siegelW_pow_eq_prime`, `imCard_eq_pow_rank`, `siegelCoeff_eq_rankSum`, `siegelCoeff_eq_zero_of_lt`, `siegel_series_one`, `siegelCoeff_one_rule`). Open: closed form of the rank-`j` sums for `j ≥ 2` |
| T3 | Lean: closed form of the rank sums. The hyperbolic step `P_{H ⊥ A'}(X) = (1 − X)(1 + pX)P_{A'}(pX)` by a border sum, climbing over `w` planes, and the normal form `H^w ⊥ A₀` for every nondegenerate form (Chevalley–Warning, splitting off a plane); Katsurada's good factor for every `A` (script `siegel_rank_sum_closed_form.py`) | **done 30 Nov 2026** (`S65/GenusHyperbolic.lean`: `border_eq_zero`, `border_of_range`, `border_sum`, `hypBase_eq`, `rankPoly_hyp`, `rankPoly_stack`, `siegel_poly_eq_rankPoly`; `S65/GenusNormalForm.lean`: `rankPoly_congr_quadF`, `rankPoly_congr_mat`, `exists_isotropic`, `split_hyperbolic`, `rankPoly_normal`, `siegel_poly_normal`, `siegel_poly_odd`, `siegel_poly_even`). `ε = χ` **done 30 Nov 2026** for odd `p` (`S65/GenusDiscriminant.lean`: `discF_split`, `not_isSquare_discF_aniso`, `siegel_poly_even_legendre`, quadric counts `quadric_count_odd/even/legendre`). Open: `ε` at `p = 2` (Arf) |
| W1 | Siegel–Weil at weight 4: the sharp range `k > 3` for `E⁽²⁾_k` (Plücker points on the cone: `#{‖p‖ ≤ X} = O(X³)`), then `E⁽²⁾_4 = Θ⁽²⁾_{E₈}` | large |

After these: S62's Hodge structures and the monodromy of the four curves `E × 0, 0 × E, Δ, Γ`, read
through the same local factors.
