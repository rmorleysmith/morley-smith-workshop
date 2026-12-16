# Tunnell's theorem for every squarefree `n`

Status, 15 December 2026 (branch `deep/tunnell-curve`). Companion files:

- `tau-track/TauTrack/CentralValue32/CongruentCurveTwo.lean`: `E_n` at the prime `2`;
- `tau-track/TauTrack/CentralValue32/CongruentCurveLFunction.lean`: `L(E_n, s)` as a twist of
  `L(f₃₂, s)`, continuation;
- `tau-track/TauTrack/CentralValue32/TwistFrickeLevel.lean`: Birch's twisting lemma at level `N`;
- `tau-track/TauTrack/CentralValue32/Eta32Fricke.lean`: `f₃₂` under `W₃₂`, the level-`64` form `g`;
- `tau-track/TauTrack/CentralValue32/TunnellAllN.lean`: the classes, the formula, the criterion,
  the values;
- `scripts/numerics/tunnell_all_n.py` (exact and floating-point checks, asserting).

Every statement below is **Lean** (no `sorry`, `axiom` or `native_decide`; `#print axioms` gives
`propext`, `Classical.choice`, `Quot.sound`) unless marked **computed** or **open**.

## 0. The statement

Let `n ≥ 1` be squarefree, `E_n : y² = x³ − n²x` (`congruentCurve n`), `ϖ = 2.6220575…` the
lemniscate constant, and

- for odd `n`: `c(n) = a(n)`, `κ(n) = 4`, where `η(8z)η(16z)θ(2z) = Σ a(n)qⁿ` and
  `2a(n) = 2#{x² + 2y² + 32z² = n} − #{x² + 2y² + 8z² = n}`;
- for even `n = 2m`: `c(n) = b(m)`, `κ(n) = 2`, where `η(8z)η(16z)θ(4z) = Σ b(m)qᵐ` and
  `2b(m) = 2#{x² + 4y² + 32z² = m} − #{x² + 4y² + 8z² = m}`

(`tunnellCoeff`, `tunnellKappa`, `TunnellAllN.lean:334`, `:338`).

**Theorem** (`L_congruentCurve_one_eq_tunnellCoeff`, `TunnellAllN.lean:358`). `L(E_n, s)` continues
to an entire function, and every analytic continuation `F` of its `L`-series to a set containing `1`
satisfies

    F(1) = c(n)² · ϖ / (κ(n) √n).

This is Tunnell's theorem (1983) with its constant. By class:

| `n mod 8` | `L(E_n, s)` is `L` of | `c(n)` | `L(E_n, 1)` | reason |
|---|---|---|---|---|
| `1` | `f₃₂ ⊗ χ_{−4n}` | `a(n)` | `a(n)²ϖ/(4√n)` | Gross's method in the Hurwitz order (`TUNNELL-CLASSES-1-2.md`) |
| `2` | `f₃₂ ⊗ χ_{−8m}` | `b(m)` | `b(m)²ϖ/(2√n)` | the same, order `U` |
| `3` | `f₃₂ ⊗ χ_{−n}` | `a(n)` | `a(n)²ϖ/(4√n)` | `TunnellConstant.L_congruentCurve_one` |
| `5` | `f₃₂ ⊗ χ_n` | `0` | `0` | root number `χ_n(−32) = −1` |
| `6` | `g ⊗ χ_{−m}`, `g = f₃₂ ⊗ χ₈` | `0` | `0` | root number `χ_{−m}(−64) = −1` |
| `7` | `f₃₂ ⊗ χ_{−n}` | `0` | `0` | root number `χ_{−n}(−32) = −1` |

In the classes `5, 6, 7` the two sides vanish for separate reasons: `c(n) = 0` by a congruence, and
`L(E_n, 1) = 0` by the sign of the functional equation. No hypothesis enters the theorem.

## 1. The `L`-series of `E_n` as a twist (Birch's twisting at the primes)

`f₃₂ = η(4z)²η(8z)²` has complex multiplication by `ℚ(i)`: `a_k(f₃₂) = 0` unless `k ≡ 1 (mod 4)`
(`LFunction_E32Q_eq_zero_of_mod_four`, `CongruentCurveLFunction.lean:57`). So a twist of `f₃₂` only
sees its character at the primes `p ≡ 1 (mod 4)`.

**Lemma 1.1** (`congruentCurve_LFunction_eq_of_twist`, `CongruentCurveLFunction.lean:96`). Let
`n ≥ 1` be squarefree and `c : ℕ → ℤ` completely multiplicative with `c(p) = 0` at the odd primes
`p | n`, `c(p)² = 1` at the odd primes `p ∤ n`, and `c(p) = (−n/p)` at the primes `p ≡ 1 (mod 4)`,
`p ∤ n`. Then `a_k(E_n) = c(k)·a_k(E₁)` for every `k`.

*Proof.* Both sides are multiplicative; compare prime powers.

- At `2`: both vanish (Lemma 1.2 and `LFunction_E32Q_two_pow`).
- At odd `p | n`: the reduction is additive (`p | Δ = 64n⁶`, `p | c₄ = 48n²`, `p¹² ∤ Δ`), and `c(p) = 0`.
- At good `p`: `a_p(E_n) = (−n/p)·a_p(E₁)` by the quadratic twist of the Frobenius trace
  (`frobeniusTrace_congruentCurveInt_legendre`, `:68`, from Zeta12's `frobeniusTrace_shortW_twist`
  and `χ₋₄(p)a_p(E₁) = a_p(E₁)`). For `p ≡ 1 (mod 4)` this is `c(p)a_p(E₁)`; for `p ≡ 3 (mod 4)`
  both are `0`. The recurrence `a(p^{e+2}) = a_p a(p^{e+1}) − p a(p^e)` is twisted by `c(p)` because
  `c(p)² = 1`.

**Lemma 1.2** (`LFunction_congruentCurve_two_pow_succ`, `CongruentCurveTwo.lean:188`).
`a_{2^{e+1}}(E_n) = 0` for every squarefree `n`. For odd `n` this is the additive criterion
(`2¹² ∤ 64n⁶`). For `n = 2m`, `Δ = 2¹²m⁶` and the criterion does not apply. Instead,
`isMinimal_congruentCurveInt_two_mul` (`:136`) shows that `y² = x³ − 4m²x` is minimal over `ℤ₂`. If
it were not, Tate's step 11 (Tau Ceti's `exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal`)
would give `r, s, t ∈ ℤ₂` with `2 | 2s`, `4 | 3r − s²`, `8 | 2t`, `16 | −4m² + 3r² − 2st`.
Modulo `8` this is a finite contradiction (`not_tate_step_eleven_mod_eight`, `:125`, by `decide`
over `(ℤ/8)³`). A minimal equation with `2 | Δ`, `2 | c₄` has additive reduction
(`LFunction_rat_of_isMinimal`, `:104`).

**Corollary 1.3** (`congruentCurve_LFunction_eq_chiD`, `:203`). For every fundamental `D ∈ {−n, n, −4n}`:
`a_k(E_n) = χ_D(k)·a_k(E₁)`. Every squarefree `n` has one (`exists_isFundamentalDiscr_congruentCurve`,
`TunnellAllN.lean:91`):

- `D = −n` for `n ≡ 3 (mod 4)`;
- `D = −4n` for `n ≡ 1, 2 (mod 4)`;
- `D = n` also for `n ≡ 1 (mod 4)`.

For `n = 2m`, `m ≡ 3 (mod 4)`, the character `χ_{−m}χ₈` also qualifies
(`congruentCurve_two_mul_LFunction_eq`, `TunnellAllN.lean:202`).

**Corollary 1.4.** The `q`-expansion of `f₃₂ ⊗ χ_D` (Tau Ceti's `CuspForm.twist`, at level
`32D²`) is the `L`-series of `E_n` (`qExpansion_twistChiD_eta32_eq_congruentCurve`, `:298`). So
`L(E_n, s)` is entire (`exists_isContinuationOn_univ_congruentCurve_of_squarefree`,
`TunnellAllN.lean:99`). Every continuation agrees with `L(f₃₂ ⊗ χ_D, s)` on its domain
(`eqOn_L_twistChiD_congruentCurve`, `:318`). The last two steps hold for any cusp form on `Γ₁(N)` whose
`q`-expansion is an integer sequence: `exists_isContinuationOn_univ_of_qExpansion` (`:263`) and
`eqOn_L_of_qExpansion` (`:277`).

The match `congruentCurve_LFunction_eq` of `TunnellCongruentNumber.lean` (`n ≡ 3 (mod 8)`) is the
case `D = −n` of Corollary 1.3. It was not rewired through the general lemma, because
`congruentCurve` is defined in that file and the general lemma imports it.

## 2. Birch's twisting lemma at level `N` (the root number `w(f)ψ(−N)`)

Let `f ∈ S₂(Γ₀(N))` with `f(−1/(Nz)) = c₀z²f(z)`, and let `ψ` be a primitive quadratic character
modulo `r` with `gcd(N, r) = 1`. `f ⊗ ψ = Σ ψ(n)aₙqⁿ` is `twistForm f ψ`
(`TwistFrickeLevel.lean:181`), a cusp form on `Γ₁(Nr²)`.

1. **Matrix identity** (`translate_fricke`, `:45`). If `r | Nuv + 1`, then
   `γ = ((Nuv+1)/r, u; Nv, r) ∈ Γ₀(N)` and `u/r − 1/(Nr²z) = γ·W_N(z + v/r)`. Hence
   `f(u/r − 1/(Nr²z)) = c₀r²z²f(z + v/r)`.
2. **Birch sum** (`birch_fricke`, `:126`). Let `H_ψ(τ) = Σ_{a mod r} ψ(a)f(τ + a/r)`. The involution
   `u ↦ −(Nu)⁻¹` of `(ℤ/r)ˣ` matches the translates, and `ψ(−(Nu)⁻¹) = ψ(−N)ψ(u)`. Hence
   `H_ψ(−1/(Nr²z)) = c₀r²z²ψ(−N)H_ψ(z)`.
3. **Twist** (`twistForm_apply`, `:195`). `f ⊗ ψ = r⁻¹g(ψ)ψ(−1)H_ψ`, from Mathlib's
   `𝓕ψ = g(ψ)ψ⁻¹(−·)`.
4. **Pseudo-eigenvalue** (`normalizedFricke_twistForm`, `:216`).
   `W_{Nr²}(f ⊗ ψ) = (c₀ψ(−N)/N)·(f ⊗ ψ)`.
5. **Functional equation** (`twistForm_functional_equation`, `:245`).
   `Λ(2 − s) = −(c₀ψ(−N)/N)Λ(s)`. If `c₀ψ(−N) = N`, then `L(f ⊗ ψ, 1) = 0`
   (`L_twistForm_one_eq_zero`, `:260`).

For a newform, `w(f) = −c₀/N`, and the sign of the twist is `w(f)ψ(−N)`. This is Birch's twisting
computation; Atkin–Li (1978) give the pseudo-eigenvalue in general. S75's `TwistFricke.lean`
(level `2`, weight `10`) was the template. Search, 15 Dec 2026: `ls` of Tau Ceti's
`NumberTheory/ModularForms/{Twist,Fricke,AtkinLehner}` and `grep -rn -i pseudo` there. Tau Ceti
defines the pseudo-eigenvalue `λ_Q(f)` of a newform (`AtkinLehner/PseudoEigenvalue.lean`,
`atkinLehnerPseudoEigenvalue`) but has no statement on the Fricke image of a twist
(`Twist/` = `Basic`, `Depletion`, `Hecke`; no `fricke` in it). In the corpus,
`git grep -l normalizedFrickeOperatorCusp -- TauTrack` lists sixteen files; besides
`TwistFrickeLevel.lean` the only ones that twist (`grep CuspForm.twist`) are S75's `twistF2`
(`f` of level `2`) and Shimura–Kohnen's `twistOne` (`f` of level `1`, `TwistCentral.lean`).

## 3. `f₃₂` and the level-`64` form `g = f₃₂ ⊗ χ₈`

- `eta32Form_frickeGL_smul` (`Eta32Fricke.lean:46`): `f₃₂(−1/(32z)) = −32z²f₃₂(z)`. This follows
  from `η(−1/τ)² = −iτη(τ)²` at `τ = 4z, 8z`, so `c₀ = −32` and `w(f₃₂) = +1`.
- `eta32Form_vadd_quarter` (`:73`): `f₃₂(z + 1/4) = i f₃₂(z)`, because `q(z + 1/4) = iq(z)` and the
  product is in `q⁴`.
- `gForm` (`:125`): `g(z) = ζ₈⁻¹f₃₂(z + 1/8)`. It is Mathlib's `CuspForm.translate` restricted along
  `Gamma0_sixtyFour_le_conjAct` (`:94`). For `γ ∈ Γ₀(64)`, Tau Ceti's
  `exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom` with `M = 8`, `a = a′ = 1` applies
  because `d² ≡ 1 (mod 8)` for odd `d`. It gives `γ′ ∈ Γ₀(32)` with `T_{1/8}γ = γ′T_{1/8}`.
- `qExpansion_gForm_coeff` (`:216`): `aₙ(g) = χ₈(n)aₙ(f₃₂)`. On the support `n ≡ 1 (mod 4)`,
  `ζ₈^{n−1} = χ₈(n)`. So `g` is the newform of `E₂ : y² = x³ − 4x` (conductor `64`; **computed**).
- `gForm_frickeGL_smul` (`:136`): `g(−1/(64z)) = −64z²g(z)`. Put `w = z − 1/8` and
  `u = W₃₂w − 1/4`. Then `1/8 − 1/(64z) = W₃₂u`, and
  `g(W₆₄z) = ζ₈⁻¹(−32u²)(−i)(−32w²)(−i)f₃₂(z + 1/8)` with `uw = −z/4`.

## 4. The classes `1` and `2` in curve form (Goal A)

- `L_congruentCurve_one_mod8_eq_1` (`TunnellAllN.lean:109`): for squarefree `n ≡ 1 (mod 8)`, every
  continuation `F` of `L(E_n, s)` to `U ∋ 1` has `F(1) = a(n)²ϖ/(4√n)`. This combines Corollary 1.4
  with `D = −4n` and the Hurwitz-glue theorem `tunnell_central_value_mod8_eq_1` (for `n > 1`) or
  `L_twistChiD_neg_four_one` (for `n = 1`).
- `L_congruentCurve_two_mul_one` (`:129`): for squarefree `2m`, `m ≡ 1 (mod 4)`,
  `F(1) = b(m)²ϖ/(2√(2m))`. Here `D = −8m = −4·(2m)` and the glue theorem is
  `tunnell_central_value_even`.

## 5. The classes `5, 6, 7` (Goal B)

**Coefficients.**

- `coeff_tunnellSeries_one_eq_zero_of_mod8` (`:290`): `a(n) = 0` for `n ≡ 5, 7 (mod 8)`, since
  `x² + 2y² (mod 8)` takes only the values `0, 1, 2, 3, 4, 6`.
- `coeff_tunnellSeries_two_eq_zero_of_mod4` (`:314`): `b(m) = 0` for `m ≡ 3 (mod 4)`, since
  `x² + 4y² (mod 4)` takes only the values `0, 1`.
- Both representation sets are empty, by `decide` over `ℤ/8` and `ℤ/4`. Hence
  `tunnellCoeff_eq_zero_of_mod8` (`:345`).

**Central values** (`L_congruentCurve_one_eq_zero_of_mod8`, `:256`).

- `n ≡ 5`: `D = n`, `χ_n(−2) = sign(n)χ₈(n) = −1`. Then `χ_n(−32) = χ_n(−2)χ_n(2)⁴ = −1`, so
  `c₀χ(−32) = 32` (`L_twistChiD_eta32_one_eq_zero`, `:158`).
- `n ≡ 7`: `D = −n`, `χ_{−n}(−2) = −1` (S75's `chiD_neg_two_of_neg`), and the same lemma applies.
- `n = 2m ≡ 6`: `m ≡ 3 (mod 4)`. `E_{2m}` has the `q`-expansion of `g ⊗ χ_{−m}`
  (`qExpansion_twist_gForm_eq_congruentCurve`, `:242`), level `64m²`. With `c₀ = −64` the
  pseudo-eigenvalue is `c₀ψ(−64)/64 = −ψ(−1) = 1`, since `ψ(2)² = 1` and `ψ(−1) = sign(−m) = −1`;
  so `c₀ψ(−64) = 64` and the sign of the functional equation is `−1`
  (`L_twist_gForm_one_eq_zero`, `:176`).

The case `n ≡ 6 (mod 8)` is the one listed as open in STRUCTURES 1.250 ("Even congruent numbers
`n ≡ 6 (mod 8)`"). Here it is closed by moving to level `64`: `χ_{−8m}` is not prime to `32`, but
`χ_{−8m} = χ₈χ_{−m}` and `χ₈` is absorbed into `g`.

## 6. Tunnell's criterion for every squarefree `n` (Goal C)

- `L_congruentCurve_one_eq_zero_iff_tunnellCoeff` (`:385`), unconditional: `F(1) = 0 ↔ c(n) = 0`.
- `L_congruentCurve_one_ne_zero_of_tunnellCoeff_ne_zero` (`:398`): `c(n) ≠ 0 → F(1) ≠ 0`.
- `tunnell_congruent_number_iff_of_rankClause_all` (`:406`): under the rank clause of BSD for `E_n`
  (`analyticOrderAt F 1 = rank E_n(ℚ)` for every continuation), `n` is congruent iff `c(n) = 0`.
- `tunnell_congruent_number_iff_ternary_odd` (`:432`): for odd `n`, `n` is congruent iff
  `#{x² + 2y² + 8z² = n} = 2#{x² + 2y² + 32z² = n}`.
- `tunnell_congruent_number_iff_ternary_even` (`:449`): for `n = 2m`, `n` is congruent iff
  `#{x² + 4y² + 8z² = m} = 2#{x² + 4y² + 32z² = m}`.
- `isCongruentNumber_of_rankClause_of_mod8` (`:421`): under the rank clause, every squarefree
  `n ≡ 5, 6, 7 (mod 8)` is congruent.

## 7. Values (Goal D)

All unconditional. The counts are finite boxes checked by plain `decide`
(`finsum_ternary_eq_card`, `:468`).

| `n` | class | `c(n)` | counts (`8`-form, `32`-form) | `L(E_n, 1)` | Lean |
|---|---|---|---|---|---|
| `1` | 1 | `1` | `2, 2` | `ϖ/4` | `L_congruentCurve_one_one` (`:578`) |
| `2` | 2 | `1` | `2, 2` | `ϖ/(2√2)` | `L_congruentCurve_two_one` (`:541`) |
| `10` | 2 | `2` | `4, 4` | `2ϖ/√10` | `L_congruentCurve_ten_one` (`:552`) |
| `17` | 1 | `−4` | `16, 4` | `4ϖ/√17` | `L_congruentCurve_17_one` (`:565`) |
| `41` | 1 | `0` | `32, 16` | `0` | `L_congruentCurve_41_one_eq_zero` (`:608`) |
| `5, 6, 7` | 5, 6, 7 | `0` | — | `0` | `L_congruentCurve_five_six_seven_one_eq_zero` (`:620`) |

`41` is congruent (`isCongruentNumber_41`: the triangle `(40/3, 123/20, 881/60)`), and so are
`5, 6, 7` (`isCongruentNumber_five_six_seven`).

## 8. Numerics

`scripts/numerics/tunnell_all_n.py` asserts the following exactly:

- the counts behind §7;
- `c(n) = 0` for squarefree `n ≡ 5, 6, 7 (mod 8)`, `n < 3000`;
- Lemma 1.1 at the primes `p < 200` for `n < 60` (point counts);
- `aₙ(g) = χ₈(n)aₙ(f₃₂) = aₙ(E₂)`, `n < 400`;
- PARI's root number of `E_n`, which is `−1` exactly in the classes `5, 6, 7` (`n < 400`).

In floating point (PARI `lfun`, tolerance `10⁻²⁵`) it asserts `L(E_n, 1) = c(n)²ϖ/(κ(n)√n)` for
every squarefree `n < 120`.

## 9. Classical results reached

- Tunnell (1983), both formulas `L(E_n, 1) = a(n)²β/(4√n)` and `L(E_{2m}, 1) = b(m)²β/(2√(2m))`,
  `β = ϖ`, for every squarefree `n`, and his criterion conditional on the rank clause (weak BSD for
  `E_n` in its rank part).
- Birch's twisting lemma and Atkin–Li's pseudo-eigenvalue `w(f ⊗ ψ) = w(f)ψ(−N)` for
  `gcd(N, cond ψ) = 1`, weight `2`, every level.
- Tate's algorithm, step 11, at `p = 2` for `y² = x³ − 4m²x` (minimal, additive).
- The classical root numbers of the congruent number curves: `w(E_n) = −1` iff
  `n ≡ 5, 6, 7 (mod 8)` (squarefree `n`). Only the direction "`−1` in the classes `5, 6, 7`" is
  proved, through the vanishing; the sign `+1` in the classes `1, 2, 3` was stated as a
  theorem on 15 Dec 2026 (1.298, `exists_cuspForm_congruentCurve_functional_equation`).

## 10. Open points

1. **The unconditional half of Tunnell's criterion, `c(n) ≠ 0 → n` not congruent.** It needs
   `L(E_n, 1) ≠ 0 → rank E_n(ℚ) = 0` (Coates–Wiles 1977 for CM curves). Construction sheet:
   - *Objects.* `E_n` with CM by `ℤ[i]`. The Hecke character `ψ_n = ψ·χ_D` of `ℚ(i)` with
     `L(E_n, s) = L(ψ_n, s)`. The `π`-power torsion of `E_n`, `π = 1 + i` or a split prime
     `π | p`, `p ≡ 1 (mod 4)`.
   - *What we have.* `IsCongruentNumber n ↔ rank > 0` (`isCongruentNumber_iff_finrank_ne_zero`).
     `F(1) ≠ 0 ↔ c(n) ≠ 0` (§6). For `n = 3`, rank `0` by a complete 2-descent
     (`Zeta12.finrank_point_curve288`). The Hecke `L`-function of `ℚ(i)` and its special values at
     the lemniscate constant (S62, `CentralValue32`).
   - *What is missing, by route.*
     - (a) Coates–Wiles: elliptic units of `ℚ(i, E_n[π^k])`, the explicit reciprocity law, and the
       `p`-adic `L`-function of `ψ_n`. None is in Mathlib, Tau Ceti or the corpus. Listing,
       15 Dec 2026: `grep -rli "elliptic unit\|ellipticUnit\|explicit reciprocity"` over Mathlib,
       Tau Ceti and `TauTrack` finds nothing; `grep -rln Coates` finds three Tau Ceti files on
       completed group algebras (`Topology/Algebra/Group/Profinite/CompletedGroupAlgebra/`).
     - (b) Rubin's Euler system of elliptic units: the same inputs.
     - (c) Kolyvagin via Heegner points on a twist of analytic rank `1` (S79 lanes D, E).
     - (d) Case by case, a complete 2-descent as for `n = 3`. This gives the classical
       non-congruence of primes `p ≡ 3 (mod 8)` but not the classes `1`, `2` in general (`41` and
       `34` are congruent). Since 1.293 the descent is general: `E_n` is `y² = x(x² + ax + b)` with
       `a = 0`, `b = −n²`, so `mem_selmerGroup_twoIsogeny_iff` (`IsogenyBSD/TwoIsogenyDescent.lean`)
       turns each Selmer class into a quartic `N² = dM⁴ − (n²/d)e⁴` and its local solubility.
       Done for Genocchi's four families, with weak BSD and `Ш(E_n)[2] = 0` for all four (1.295, 1.298,
       `docs/CONGRUENT-DESCENT.md`).
   - *Next theorem.* The uniform 2-descent for primes `p ≡ 3 (mod 8)`. It is finite and local, and
     it is the first family where `c(n) ≠ 0 → n` not congruent can be proved without BSD.
2. **The sign `+1` in the classes `1, 2, 3`.** Done 15 Dec 2026 (1.298, `CongruentDescent/RootNumber.lean`): the
   functional equation of `L(E_n, s)` at level `32n²` or `16n²` with sign `+1` exactly in the classes `1, 2, 3`, by Birch's
   lemma applied to `f₃₂ ⊗ χ_D` and `(f₃₂ ⊗ χ₈) ⊗ χ_D`. The original note follows. It is the same computation: for `n ≡ 3`, Lemma §2 with `ψ = χ_{−n}`, `c₀ = −32`. For
   `n ≡ 1, 2`, `χ_{−4n}` and `χ_{−8m}` are not prime to `32`, and the twist `g ⊗ χ_{−n}` (`n ≡ 1`)
   or `f₃₂ ⊗ χ_{−m}` composed with `χ₈`-twists would be needed.
3. **The twist `f₃₂ ⊗ χ_D` with `2 | D` at its exact level.** The corpus works at level `32D²`;
   Atkin–Li's sharper level is not used.
