# The twists of 17a1 and 19a1 by −8: rank one, Ш[p] and the analytic side of BSD

Lean folder: `tau-track/TauTrack/TwistFamily/` (thirteen files; STRUCTURES 1.294 for the first
seven). Script: `scripts/numerics/twist_family_check.py` (75 exact checks). Date: 15 December 2026.

Let `K = ℚ(√−2)`, `χ₋₈` its quadratic character, and `E = 17a1` or `19a1`. Both primes `17` and
`19` split in `K`, so `K` satisfies the Heegner hypothesis for `E`, and the corpus has the Heegner
systems `ringClassHeegnerPoints17Base`, `ringClassHeegnerPoints19Base` with
`yK17_not_mem_nsmul`, `yK19_not_mem_nsmul`. The twists of `E` by `χ₋₈` are the curves

| Curve | Model (Lean) | Conductor | Torsion | Generator | Kodaira at 2 / at N | Tamagawa |
|---|---|---|---|---|---|---|
| `M17` | `y² = x³ − 44x + 7120` (`Instances.M17`) | `1088 = 2⁶·17` | `ℤ/2`, `(−20, 0)` | `Pm17 = (−3, 85)` | `I₈*` / `I₄` | `2 · 4` |
| `M19` | `y² = x³ − 2x² − 36x + 118` (`Instances.M19`) | `1216 = 2⁶·19` | `0` | `G19 = (9, 19)` | `II` / `I₃` | `1 · 3` |

with `(−3, 85)` the image of the Heegner minus part of `17a1` (`Saturation17.lean`) and
`2·G19 = (17/4, 19/8)` that of `19a1` (`Saturation19.lean`). Both models are global minimal models,
and `w(M17) = w(M19) = −1` (script, items 3–6).

## 1. Results

| Statement | Lean name | File |
|---|---|---|
| `rank M17(ℚ) = 1` | `finrank_point_twist17_eq_one` | `Twist17.lean` |
| `Ш(M17/ℚ)[p] = 0` for every odd prime `p` | `sha_twist17_eq_bot` | `Twist17.lean` |
| `ℤ·Pm17` has finite index in `M17(ℚ)` | `finiteIndex_zmultiples_Pm17` | `Twist17.lean` |
| `rank M19(ℚ) = 1` | `finrank_point_twist19_eq_one` | `Twist19.lean` |
| `Ш(M19/ℚ)[p] = 0` for every prime `p ≥ 5` | `sha_twist19_eq_bot` | `Twist19.lean` |
| `M19(ℚ) = ℤ·G19` | `zmultiples_G19_eq_top` | `Twist19.lean` |
| the same for the models `quadTwist curve17a1 (−2)`, `quadTwist curve19a1 (−2)` | `finrank_point_quadTwist17_eq_one`, `sha_quadTwist17_eq_bot`, `…19…` | `Twist17/19.lean` |
| `rank E(K) = 1`, `Ш(E/K)[p] = 0` | `finrank_point_K_E17Q_eq_one`, `sha_K_E17Q_eq_bot`, `…19…` | `Twist17/19.lean` |
| `rank E(K) = rank E(ℚ) + rank M(ℚ)` | `finrank_K_E17Q_eq_add`, `finrank_K_E19Q_eq_add` | `TwistSum.lean` |
| `(quadTwist W D)_ℚ = (W_ℚ).quadraticTwistOf 0 (−D)` | `quadTwist_baseChange_eq_quadraticTwistOf` | `TwistSum.lean` |
| `aₙ(M19) = χ₋₈(n) aₙ(19a1)` for every `n` | `LFunction_M19` | `LFunction19.lean` |
| `L(M19, s)` is entire, equal to `L(f₁₉ ⊗ χ₋₈, s)` | `exists_isContinuationOn_univ_M19`, `continuation_M19_eq_L` | `LFunction19.lean` |
| `L(M19, 1) = 0` | `continuation_M19_one_eq_zero`, `L_twist19_one_eq_zero` | `LFunction19.lean` |
| WeakBSD for `M19` from `L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0` | `weakBSD_M19_of_deriv_ne_zero` | `LFunction19.lean` |
| `a_p(M17) = (−8/p) a_p(17a1)` at every odd `p`; `L(f₁₇ ⊗ χ₋₈, 1) = 0` | `frobeniusTrace_M17_zmod`, `L_twist17_one_eq_zero` | `LFunction17.lean` |
| WeakBSD for `M17` from `a_{2ᵏ}(M17) = 0` and `L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0` | `weakBSD_M17_of_two_of_deriv_ne_zero` | `LFunction17.lean` |
| `M17` is minimal at 2 | `isMinimal_M17_two` | `Minimal17.lean` |
| `a_{2^{e+1}}(M17) = 0`; `aₙ(M17) = χ₋₈(n) aₙ(17a1)` for every `n` | `LFunction_M17_two_pow`, `LFunction_M17` | `Minimal17.lean` |
| `L(M17, s)` entire, `= L(f₁₇ ⊗ χ₋₈, s)`, vanishing at 1 | `exists_isContinuationOn_univ_M17`, `continuation_M17_eq_L`, `continuation_M17_one_eq_zero` | `Minimal17.lean` |
| WeakBSD for `M17` from `L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0` | `weakBSD_M17_of_deriv_ne_zero` | `Minimal17.lean` |
| `L′(F, 1) = 2x Σ aₘ J(m x)` for any `F ∈ S₂(Γ)` with `F ∣ W_N = F`, `|aₘ| ≤ C m²` | `DerivSeries.hasDerivAt_L_series` | `DerivSeries.lean` |
| `L′(F, 1) ≠ 0` from a rational certificate | `DerivSeries.deriv_L_ne_zero_of_certificate` | `DerivSeries.lean` |
| `(f ⊗ χ₋₈)(−1/(N′z)) = N′ z² (f ⊗ χ₋₈)(z)`, `N′ = 64N` | `twistEight_fricke` | `TwistDeriv.lean` |
| `L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0`; simple zero at 1 | `deriv_L_twist19_ne_zero`, `analyticOrderAt_L_twist19` | `Deriv19.lean` |
| **WeakBSD for `M19`** | `weakBSD_M19` | `Deriv19.lean` |
| `L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0`; simple zero at 1 | `deriv_L_twist17_ne_zero`, `analyticOrderAt_L_twist17` | `Deriv17.lean` |
| **WeakBSD for `M17`** | `weakBSD_M17` | `Deriv17.lean` |

All of these have `#print axioms` equal to `[propext, Classical.choice, Quot.sound]`.

## 2. Rank one and Ш[p] by descent from `K`

The route does not pass through Gross–Zagier, the class number of `K`, or `rank E(ℚ) = 0`. It
uses three inputs: Kolyvagin's theorem over `K` for `E` (corpus, `Kolyvagin/MainGood.lean`), an
isomorphism `M_K ≅ E_K`, and a point of infinite order on `M(ℚ)`.

1. **Kolyvagin over `K`.** `kolyvagin_rank_and_sha_over_K_of_good` (and `_of_local` at `p = N`)
   with the Heegner systems above give `rank E(K) = 1`, `Ш(E/K)[p] = 0` and `E(K)[p] = 0`. The
   primes allowed are those at which `ρ̄_{E,p}` is surjective: `p ≠ 2` for `17a1`
   (`rhoBarSurjective_17a1`), `p ∉ {2, 3}` for `19a1` (`rhoBarSurjective_19a1`; `19a1` has a
   rational point of order 3).
2. **Transport to `M_K`** (`card_selmerGroup_eq_prime_of_smul_eq`). For `C • M_K = E_K` the change
   of variables is an isogeny of degree one (TauCeti `variableChangeIsogeny`), so it identifies
   `Ш[p]`, `M(K)[p]` and the rank, and the Selmer count
   `#Sel_p = p^r · #M(K)[p] · #Ш[p]` (`card_selmerGroup_eq_card_mul_card_torsionBy`) gives
   `#Sel_p(M/K) = p`. Over `K` the change is `changeK17`, `changeK19`: the twist isomorphism
   `quadTwistVarChange` of `QuadTwist.lean` (scaling by `√−2`) composed with the rational change
   of `Saturation17/19.lean`.
3. **Restriction to `ℚ`** (`card_selmerGroup_le_card_selmerGroup_baseChange`). For odd `p` the
   restriction `H¹(ℚ, M[p]) → H¹(K, M[p])` is injective (inflation–restriction with
   `[K : ℚ] = 2` prime to `p`; corpus `torsionRes_sepEquiv_injective`) and carries Selmer classes
   to Selmer classes (`torsionRes_sepEquiv_mem_selmerSpace`), so `#Sel_p(M/ℚ) ≤ p`.
4. **Count** (`finrank_eq_one_and_sha_eq_bot_of_card_selmerGroup_le`). A point of infinite order
   gives `r ≥ 1`; then `p^r · #M(ℚ)[p] · #Ш(M/ℚ)[p] ≤ p` forces `r = 1`, `M(ℚ)[p] = 0` and
   `Ш(M/ℚ)[p] = 0`.

`finrank_eq_one_and_sha_eq_bot_of_twist` packages steps 2–4 for any number field `K` of degree 2,
any pair `E, E'` over `ℚ` isomorphic over `K`, and any odd prime `p`.

**Generators.** `zmultiples_eq_top_of_forall_prime_nsmul_ne` (`Descent.lean`): in a torsion-free
group of rank one, an element divisible by no prime generates (Cauchy's theorem in the finite
quotient, then Bézout). For `M19` the inputs are `torsion_M19_eq_bot` and `nsmul_ne_G19` (`n ≥ 3`)
from the corpus, and `two_nsmul_ne_G19`: `#M19(𝔽₃) = 6` (`decide +kernel` on `𝔽₃ × 𝔽₃`) and
`3·(G19 mod 3) ≠ 0`, so `G19 ∉ 2·M19(ℚ)` by the corpus's reduction lemma `nsmul_ne_some_of_card`.

**Rank sums** (`TwistSum.lean`). `quadTwist W D` is TauCeti's `quadraticTwistOf 0 (−D)` on the
nose, and `Zeta12.RankTwistSum` gives `rank W(K) = rank W(ℚ) + rank W^K(ℚ)`. With this,
`rank M(ℚ) = 1` follows a second time from the corpus's `rank E(ℚ) = 0`
(`finrank_point_twist17_eq_one'`), and conversely `rank E(ℚ) = 0` follows from the descent
(`finrank_point_E17Q_eq_zero_of_twist`, `…19…`).

## 3. The `L`-function

`TwistLFunction.lean` states the analytic steps for any `HalfDiffData N` (newform
`f = (θ_a − θ_b)/2` of prime level `N ≥ 5`, `a_N = 1`) and any curve `M` over `ℚ` with
`aₙ(M) = χ₋₈(n) aₙ(f)`.

* **Traces.** Over `𝔽_p`, `p` odd, the reduction of `M` is a change of variables of TauCeti's twist
  of the reduction of `E` by `X² + 2` (`quadraticTwistOf_curve17a1_map`: translation `x ↦ x + 2`;
  `quadraticTwistOf_curve19a1_map`: scaling by `2`), and TauCeti's `frobeniusTrace_quadraticTwistOf`
  gives `a_p(M) = (−8/p) a_p(E)`. This holds at `p = N` as well, where both traces are `±1`.
* **Coefficients** (`LFunction_eq_chi8_mul_of_traces`). Both `n ↦ aₙ(M)` and `n ↦ χ₋₈(n)aₙ(E)`
  are multiplicative; at good `p` the Hecke recurrence carries `χ₋₈(p)² = 1`; at `N`
  (`N ∥ Δ` to a power below 12) `a(Nᵉ) = a_Nᵉ` (`LFunction_baseChange_prime_pow_of_dvd`); at `2`
  the coefficients of `M` must vanish. For `M19`, `2⁶ ∥ Δ` and `2 ∣ c₄`, so the corpus's additive
  criterion (`LFunction_baseChange_prime_pow_succ_of_additive`, which needs `2¹² ∤ Δ`) applies.
* **Modularity and continuation.** `FrickeLevel.twistForm f χ₋₈ ∈ S₂(Γ₁(64N))` has coefficients
  `χ₋₈(n)aₙ(f)`; TauCeti's `CuspForm.hasEntireExtension_qExpansion_coeff` gives the entire
  continuation, and `S48.eqOn_of_differentiable_of_eq_on_lt_re` the uniqueness on any domain.
* **Root number.** `halfDiff_cusp_frickeGL_smul`: `f(−1/(Nz)) = −N z² f(z)` (Fricke sign `−1`).
  Birch's twisting lemma at level `N` (`FrickeLevel.L_twistForm_one_eq_zero`) gives root number
  `w(f)χ₋₈(−N) = −1` whenever `N ≡ 1, 3 (mod 8)`, hence `L(f ⊗ χ₋₈, 1) = 0`
  (`L_twistEight_one_eq_zero`). For `17`: `−17 ≡ 7`; for `19`: `−19 ≡ 5 (mod 8)`.
* **Weak BSD** (`weakBSD_of_twist`). With `rank M(ℚ) = 1`, the vanishing at `1`, and
  `L′(f ⊗ χ₋₈, 1) ≠ 0`, the order of vanishing is one and `FormalConjectures.WeakBSD` holds.

**Minimality of `M17` at 2** (`AdditiveMinimal.lean`, `Minimal17.lean`). `v₂(Δ) = 18 ≥ 12`, so the
corpus's additive criterion does not apply. TauCeti's Tate algorithm
(`exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal`) reduces non-minimality to a change
of variables `(1, r, s, t)` after which `2 ∣ a₁`, `4 ∣ a₂`, `8 ∣ a₃`, `16 ∣ a₄`, `64 ∣ a₆`. For
`M17` this needs `3r − s² ≡ 0 (mod 4)` and `3r² − 2st ≡ 44 (mod 16)`; modulo 8 the second forces
`r ≡ 2 (mod 4)`, and then `s² ≡ 2 (mod 4)` (`M17_mod_eight`, `decide`). `AdditiveMinimal.lean` turns a
minimal model with `p ∣ Δ`, `p ∣ c₄` into `a_{p^{e+1}} = 0` for any `v(Δ)`
(`LFunction_baseChange_prime_pow_succ_of_isMinimal`).

**The derivative** (`JBounds.lean`, `DerivSeries.lean`, `TwistDeriv.lean`, `Deriv19.lean`,
`Deriv17.lean`). Normalisation: `twistEight D` is a cusp form on `Γ₁(N′)`, `N′ = N · 8²`
(`1216 = 19 · 64`, `1088 = 17 · 64`), and Birch's lemma with `c₀ = −N`, `r = 8`, `χ₋₈(−N) = −1` gives

  `F(−1/(N′z)) = N′ z² F(z)`,

i.e. `F` is fixed by `W_{N′} = (0, −1; N′, 0)` acting by `F ∣₂ W = det^{1} (cz + d)^{−2} F(Wz)`
(TauCeti's `normalizedFrickeOperatorCusp`, eigenvalue `+1`); the sign of the functional equation of
`L(F, s)` is `−1`. For any `F ∈ S₂(Γ)` with this relation, `1` a strict period and real coefficients
`|aₘ| ≤ C m²`, put `ψ(t) = F(it/√N′)`, so `ψ(1/t) = −t² ψ(t)` and
`Λ(s) = ∫₀^∞ t^{s−1} ψ(t) dt` (TauCeti's `frickeCompletedL`). Folding `(0, 1]` onto `[1, ∞)`:

  `Λ(1) = 0`,  `Λ′(1) = 2 ∫₁^∞ log t · ψ(t) dt = 2 Σ aₘ J(m x)`,  `x = 2π/√N′`,
  `J(y) = ∫₁^∞ log t · e^{−yt} dt = E₁(y)/y`,

and `L′(F, 1) = 2x Σ aₘ J(m x)` (`hasDerivAt_L_series`, through the corpus's
`Rank389.hasDerivAt_L_one_of_eq_zero`). For `M`, `|aₘ| ≤ d(m)√m ≤ m²` is the corpus's Hasse bound
(`abs_LFunction_le_card_divisors_mul_sqrt`). The certificate (`series_pos_of_certificate`) uses:

* `J(x) ≥ ℓ`: `log` lies above its chords on `[2ᵏ, 2^{k+1}]`, `k = 0, …, 4` (`le_J_chords`), which
  integrate to rational expressions in `1/x` and `e^{−x}` (`le_J_of_bounds`);
* `J(m x) ≤ Uₘ` where `aₘ < 0`: `log t ≤ log a − 1 + t/a` (`J_mul_le_of_bounds`);
* the tail `Σ_{m>K} m² J(m x) ≤ x^{−2} e^{−(K+1)x}/(1 − e^{−x})`;
* `aₘ` for `m ≤ 25` from point counts over `𝔽_p`, `p ≤ 23` (`decide +kernel`, one prime per
  declaration), the Hecke recursion, multiplicativity and `a_{2ᵏ} = 0`.

| | `x` | `ℓ ≤ J(x)` | negative terms | tail (`m > 25`) | `L′(M, 1)` (PARI) |
|---|---|---|---|---|---|
| `M19` | `0.1801826…` | `7.0175` (true `7.2646`) | `≤ 3.398` (`m = 3, 5, 17, 21`) | `≤ 1.726` | `1.7390246…` |
| `M17` | `0.1904870…` | `6.4138` (true `6.6290`) | `≤ 0.614` (`m = 7, 9, 19, 23, 25`) | `≤ 1.123` | `2.5250261…` |

The enclosures use Mathlib's `π` and `log 2` bounds and the Taylor bound with remainder for `e^{−x}`;
all inequalities are checked by `norm_num` in `ℚ` and again in the script (item 8).

## 4. What remains

1. **The full BSD formula.** PARI gives `L′(M, 1)/(Ω c R/T²) = 1` to 37 digits for both curves
   (script), i.e. `#Ш_an = 1`. The Lean side has `Ш[p] = 0` for odd `p` (`M17`) and `p ≥ 5`
   (`M19`); the regulator, the real period and `Ш[2]`, `Ш(M19)[3]` remain.
2. **`Ш[2]` and `Ш[3]`.** Kolyvagin's theorem in the corpus needs `p` odd and `ρ̄_{E,p}` surjective;
   `Ш(M19/ℚ)[3]` is not covered because `19a1` has a rational 3-torsion point. PARI's analytic
   order `#Ш_an = 1` for both twists.
3. **Exact generator of `M17(ℚ)`.** `M17(ℚ) = ℤ·Pm17 ⊕ ℤ/2·(−20, 0)` (PARI saturation). The Lean
   statement proved is the finite index of `ℤ·Pm17`; the exact statement needs the torsion
   subgroup to be exactly `{0, (−20, 0)}` (the corpus proves `#torsion ∣ 4`) and the
   non-divisibility of `Pm17` and `Pm17 + T₂` by 2.

## 5. What generalises

* `Descent.lean` is general: any number field `K` of degree 2, any `E, E'` over `ℚ` isomorphic over
  `K`, any odd prime `p`. Given Kolyvagin over `K` for `E` at `p` and a point of infinite order on
  `E'(ℚ)`, it gives `rank E'(ℚ) = 1`, `E'(ℚ)[p] = 0`, `Ш(E'/ℚ)[p] = 0`.
* The Kolyvagin input exists in the corpus for every `E` with a `RingClassHeegnerPoints` system,
  surjective `ρ̄_{E,p}` and the local conditions (`kolyvagin_rank_and_sha_over_K_of_good`). The
  class number of `K` and the discriminant condition `discr K ∉ {−3, −4}` enter only through that
  theorem.
* `DerivSeries.lean` is general: any weight-2 cusp form on an arithmetic `Γ` with `1` a strict
  period, `F(−1/(Nz)) = N z² F(z)`, real coefficients with `|aₘ| ≤ C m²`. `TwistDeriv.lean` is
  general in `HalfDiffData N` with `χ₋₈(−N) = −1` and any curve with the twisted coefficients; a new
  instance needs only `aₘ` for `m ≤ K` and the enclosures of `x`.
* `TwistLFunction.lean` is general in the prime level `N` with `N ≡ 1, 3 (mod 8)` and in the curve
  `M`; the trace lemma `frobeniusTrace_eq_chi8_mul_of_smul` needs only a model identity over `𝔽_p`.
  The character `χ₋₈` enters through `chi8_natCast` and `fundamentalDiscriminantChar_neg_eight`;
  for another imaginary quadratic discriminant `D` the same proofs apply with `χ_D` and the twist
  by `X² − D/4`.

## 6. Classical sources (recalled)

* V. A. Kolyvagin, *Euler systems* (1990), and B. H. Gross, *Kolyvagin's work on modular elliptic
  curves* (1991): the descent from `K` to `ℚ` through the `±`-parts of `E(K)`, of which steps 2–4
  above are the Selmer-counting form.
* Birch's twisting lemma, and A. O. L. Atkin and W.-C. W. Li, *Twists of newforms and
  pseudo-eigenvalues of W-operators* (1978): the root number of a twist,
  `w(f ⊗ χ) = w(f) χ(−N)` for `χ` primitive quadratic of conductor prime to `N`.
* J. Tate, *Algorithm for determining the type of a singular fibre* (1975): the Kodaira types and
  Tamagawa numbers in the table, and the minimality step for `M17` at 2.
* B. J. Birch and H. P. F. Swinnerton-Dyer, *Notes on elliptic curves II* (1965), and
  J. E. Cremona, *Algorithms for modular elliptic curves* (1997, §2.13): `L^{(r)}(f, 1)` as a series
  in `aₙ` and the functions `G_r(2πn/√N)`; for `r = 1`, `G₁(y) = E₁(y)`, and `2x Σ aₘ J(m x)` is
  `2 Σ (aₘ/m) E₁(2πm/√N)`.
