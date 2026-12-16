# The Schottky form in degree three: `J⁽³⁾ = 0` with no hypothesis

14 December 2026. Branch `deep/j3`. Lean files `tau-track/TauTrack/Hub/SchottkyGenusThree*.lean`,
script `scripts/numerics/schottky_genus3_relation.py`.

## Result

`J⁽ⁿ⁾ = Θ⁽ⁿ⁾_{E₈}² − Θ⁽ⁿ⁾_{D₁₆⁺}` (`S46.schottky n`, a Siegel modular form of weight 8 and degree `n`).

| Statement | Lean name (`TauTrack.Hub.SchottkyGenusThree`) | Status |
|---|---|---|
| `J⁽³⁾ = 0` on `Fin 3`, on `Deg 2`, on every index type of cardinality 3 | `schottky_fin_three_eq_zero`, `schottky_three_eq_zero`, `schottky_eq_zero_of_card_eq_three` | proved, no hypothesis |
| `Θ⁽³⁾_{E₈⊕E₈} = Θ⁽³⁾_{D₁₆⁺}` | `thetaAgree_three`, `schottkyVanishes_three` | proved |
| `J⁽⁴⁾` is a cusp form and `J⁽⁴⁾ ≠ 0` | `exists_cusp_ne_zero_four` (on `Deg 3`), `isCusp_and_ne_zero_schottky_four` (on `Fin 3 ⊕ Fin 1`) | proved, no hypothesis |
| `Φ J⁽⁴⁾ = 0`, `J⁽⁴⁾ ≠ 0` | `phi_schottky_four_eq_zero` | proved |
| `S₈(Γ₄) ≠ 0` | `not_noCuspForms_four` | proved |
| `J⁽ⁿ⁾ = 0 ⟺ n ≤ 3` | `schottky_deg_eq_zero_iff`, `schottky_fin_eq_zero_iff` | proved |
| `J⁽ⁿ⁾` is a cusp form `⟺ n ≤ 4`; a non-zero cusp form `⟺ n = 4` | `isCusp_schottky_deg_iff`, `isCusp_and_ne_zero_schottky_deg_iff` | proved |
| `J⁽⁴⁾(diag(Z₁, Z₃)) = 0` | `schottkyForm_E8_D16_one_three` | proved |
| `S₈(Γ₃) = 0` (`NoCuspForms (Deg 2) 8`) | — | not proved here (a dimension fact; no longer used) |

All of these depend only on `propext`, `Classical.choice`, `Quot.sound`.

## Objects

* `Θ[α](Z) = Σ_{p ≡ α (2)} exp(πi pᵀZp/2)`, `α ∈ (ℤ/2)ⁿ`: the second order theta constants
  (`SchottkyGenusTwo.theta2`).
* `Q_{e,s}(X) = Σ_α (−1)^{s·α} X_α X_{α+e}` (`qForm`); `powerSum k X = Σ_{e,s} Q_{e,s}(X)^k`.
* `θ[a; b](Z) = Σ_{m ∈ ℤⁿ} (−1)^{b·m} exp(πi (2m+a)ᵀZ(2m+a)/4)` for integer vectors `a, b`
  (`thetaChar`): the thetanull of characteristic `(a/2, b/2)` without the constant `i^{a·b}`.
* In degree 3: `r₁ = Π_{s ∈ ⟨e₂,e₃⟩} θ[0; s]`, `r₂ = Π_{s ∈ e₁+⟨e₂,e₃⟩} θ[0; s]`,
  `r₃ = Π_{s ∈ ⟨e₂,e₃⟩} θ[e₁; s]` (`rOne`, `rTwo`, `rThree`), and the corresponding products
  `A, B, C` of four `Q`'s (`prodA`, `prodB`, `prodC`).

## The four steps

0. (`Hub/SchottkyGenusTwo.lean`, earlier) `4ⁿ J⁽ⁿ⁾(Z) = powerSum 4 (Θ(Z))² − 2ⁿ powerSum 8 (Θ(Z))` in
   every degree.
1. **The polynomial identity** (`SchottkyGenusThreePoly.lean`, `powerSum_schottky_fin_three`): in the
   eight variables `X_α`,

       (Σ Q⁴)² − 8 Σ Q⁸ = −336 · (A² + B² + C² − 2AB − 2AC − 2BC).

   The right side is `−336 (√A+√B+√C)(√A+√B−√C)(√A−√B+√C)(√A−√B−√C)`.
2. **The addition formula** (`SchottkyGenusThreeTheta.lean`, `thetaChar_sq`, every degree):
   `θ[a; b](Z)² = Q_{a,b}(Θ(Z))`. Substitution `(m, m′) ↦ (m + m′ + a, m − m′)`.
3. **The three-term relation** (`SchottkyGenusThreeRelation.lean`, `riemann_three_term`):
   `r₁ = r₂ + r₃` on `ℍ₃`. In degree one this is Jacobi's `θ₃⁴ = θ₄⁴ + θ₂⁴`.
4. (`SchottkyGenusThree.lean`) `A = r₁²`, `B = r₂²`, `C = r₃²`, so the right side of step 1 vanishes
   at the theta constants: `powerSum_theta2_fin_three`, then `schottkyVanishes_three`.

### Step 1: Hadamard quadruples

With `U_i = X_{0i}`, `V_i = X_{1i}` (`i ∈ (ℤ/2)²`), the 36 non-zero `Q_{e,s}` are nine quadruples,
each the Hadamard transform over `(ℤ/2)²` of a 4-vector `h`: `a_i = U_i² + V_i²`, `b_i = U_i² − V_i²`
(for `e = 0`), `c_i = 2U_iV_i` (for `e = e₁`), and twice the four products `X_αX_{α+e}` for the six
other `e`. Power sums of a Hadamard quadruple of orders 4 and 8 are polynomials `F4`, `F8` in the
squares `h_i²` and the product `Π h_i` (`quad4`, `quad8`, four variables). For `e ≠ 0` the product is
always `ω = 16 Π X_α`, and every square is a polynomial in `a, b`. In the nine variables `a, b, ω`
the two sides have 136 and 122 monomials and differ by `473088 (ω² − Π(a_i² − b_i²))`
(`poly_abw`: one `linear_combination`, about 10 s). `A = N(a)`, `B = N(b)`, `C = N(c)` with `N` the
norm form of `(ℤ/2)²` and `c_i² = a_i² − b_i²`: three Pythagorean vectors.

### Step 3: the triality of `D₄`

As sums over `M ∈ ℤ^{4×3}` with `F(p) = Π_j exp(πi p_jᵀZp_j/4)`, `c(M) = (−1)^{M₁₁+M₃₁+M₂₂+M₃₂}`:
`r₁ = Σ c(M)F(2M)`, `r₂ = Σ c(M)(−1)^{σ₀(M)}F(2M)`, `r₃ = Σ c(M)F(2M + 1⊗e₁)`, `σ_a` = parity of the
sum of column `a`.

* The row permutations `(01)(23)`, `(02)(13)` multiply `c` by `(−1)^{σ₁}`, `(−1)^{σ₂}`: only
  `σ₁ = σ₂ = 0` contributes (`double1`, `double2`, `quadruple`).
* On the odd side `M₀ ↦ −M₀ − e₁` flips `σ₀` (`tsum_eps_odd`).
* The Hadamard matrix `H` of order 4 on the rows has `(HM)ᵀ(HM) = 4MᵀM` (`F_hd`), and
  `M ↦ (HM − 1⊗e₁)/2` is a bijection `{σ = (1,0,0)} → {σ = (0,0,0)}` preserving `c`
  (`tsum_condE_eq_tsum_condO`). `½H` exchanges the cosets `D₄ + (1,0,0,0)` and `D₄ + (½,½,½,½)`.

## Script checks (`scripts/numerics/schottky_genus3_relation.py`, all pass)

* A (40 digits, a random point of `ℍ₃`): `θ[a;b]² = Q_{a,b}` for the 64 characteristics; `θ[a;b] = 0`
  for `a·b` odd; `|r₁ − r₂ − r₃| ≈ 10⁻⁴⁰` with `|r₁| ≈ 0.99`; the other sign patterns fail;
  `(ΣQ⁴)² − 8ΣQ⁸ ≈ 10⁻³⁸` against `8ΣQ⁸ ≈ 64`.
* B (exact, eight variables): the identity of step 1 with `c = −336`; 471 monomials; `A, B, C` have
  90, 90, 11 monomials.
* C (exact): the parity bookkeeping of `H`.
* D (exact, nine variables): the form of the identity that Lean checks, constant `473088`.

## What was listed (14 December 2026)

`grep -rlE` over `tau-track/TauTrack`, `.lake/packages/TauCeti/TauCeti` (commit `0ebf08ec8a`) and
`.lake/packages/mathlib/Mathlib` for: theta characteristic, thetanull, Riemann theta
formula/relation, Jacobi quartic, addition formula, duplication formula, `θ₃⁴`.

* Corpus: `CentralValue32/JacobiQuartic.lean` (`jacobi_quartic`: `φ⁴ = φ(−x)⁴ + 16xψ(x²)⁴` as formal
  power series, by a differential equation); `Hub/ThetaLanden.lean` (Landen's transformation in
  degree one, the substitution `(p, q) ↦ (p+q, p−q)` on `ℤ²`); `Siegel/ParityGenusTwo.lean`
  (characteristics of genus two and their parity); `S73/BolzaThetaTransform.lean` (integer
  characteristics of genus two, covariance of `det Im · |θ|⁴`); `Hub/K12Theta.lean`. No thetanulls
  with characteristics in general degree, no addition formula, no Riemann theta formula.
* TauCeti: the four Jacobi theta functions of one variable
  (`Analysis/SpecialFunctions/JacobiTheta/Basic.lean`; its header names Riemann's theta formula as a
  goal, no theorem of that name); `ModularLambda/Basic.lean` mentions `θ₃⁴ = θ₂⁴ + θ₄⁴` in a
  docstring. Nothing in degree `> 1`.
* Mathlib: no hit for theta characteristics, thetanulls or Riemann's theta formula.

## What failed

* `ring` on the eighth powers of the eight linear forms `Q_{0,s}` in the eight squares `X_α²`
  (a calibration with two such powers on each side) did not finish in three minutes and is the
  likely cause of the out-of-memory crash of 14 December. The identity in the eight `X_α` is not
  attempted by `ring` anywhere; the coordinates `a, b, ω` remove the problem.
* `congr 1` on goals `cexp _ = cexp _` and on sums of `tsum`s ran into `whnf` timeouts; replaced by
  `congrArg cexp` and explicit rewrites.

## Sources

Witt (1941): the conjecture `Θ⁽³⁾_{E₈⊕E₈} = Θ⁽³⁾_{D₁₆⁺}`. Igusa (1967), Kneser (1967): proofs.
Igusa (1981): `J⁽⁴⁾` is Schottky's relation. Runge (1993): the ring of modular forms of genus three in
the second order theta constants and the relation of degree 16. All recalled, not checked against
the texts. The proofs here do not follow a text: the arrangement by joint weight enumerators,
Hadamard quadruples and one three-term relation is our own; the facts are classical.
