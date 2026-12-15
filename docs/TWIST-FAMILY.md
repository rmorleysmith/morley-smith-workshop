# The twists of 17a1 and 19a1 by −8: rank one, Ш[p] and the analytic side of BSD

Lean folder: `tau-track/TauTrack/TwistFamily/` (eighteen files; STRUCTURES 1.294 for the first
seven, 1.296 for the next nine, 1.299 for `ShaTwo19` and `Deriv37`). Script: `scripts/numerics/twist_family_check.py` (108 exact checks). Date: 15 December 2026.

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
| `M17(ℚ)_tors = {0, (−20, 0)}` | `Generator17.torsion_M17`, `mem_torsion_M17_iff` | `Generator17.lean` |
| **`M17(ℚ) = ℤ·(−3, 85) ⊕ ℤ/2·(−20, 0)`** | `zmultiples_Pm17_sup_zmultiples_T2_eq_top`, `zmultiples_Pm17_inf_zmultiples_T2_eq_bot`, `exists_eq_zsmul_Pm17`, `zsmul_Pm17_add_injective` | `Generator17.lean` |
| `#Sel₂(M17/ℚ) = 4` | `ShaTwo17.card_selmerGroup₂_modelM17_eq_four` | `ShaTwo17.lean` |
| **`Ш(M17/ℚ)[2] = 0`**; `Ш(M17/ℚ)[p] = 0` for every prime `p` | `sha_torsionBy_two_M17`, `sha_torsionBy_prime_M17` | `ShaTwo17.lean` |
| `#Sel₂(M19/ℚ) = 2`; `M19(ℚ)[2] = 0` | `ShaTwo19.card_selmerGroup₂_M19_eq_two`, `card_ker_nsmul_two_modelM19` | `ShaTwo19.lean` |
| **`Ш(M19/ℚ)[2] = 0`**; `Ш(M19/ℚ)[p] = 0` for every prime `p ≠ 3` | `sha_torsionBy_two_M19`, `sha_torsionBy_prime_M19` | `ShaTwo19.lean` |
| `L′(f₃₇, 1) ≠ 0`, the simple zero and analytic rank one of `newform37`, from the general certificate | `Deriv37.deriv_L_newform37_ne_zero_cert`, `analyticOrderAt_L_newform37_cert`, `analyticRank_newform37_cert` | `Deriv37.lean` |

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

**The generator of `M17(ℚ)`** (`Generator17.lean`). `x³ − 44x + 7120 = (x + 20)((x − 10)² + 256)`,
so the rational 2-torsion is `{0, T2}`. If `2Q = T2`, the tangent at `Q = (x, y)` passes through
`T2`: `y = ℓ(x + 20)`, `ℓ² = 2x − 20`, whence `(x + 20)(x − 14)(x + 54) = 0` and `ℓ² ∈ {8, −128}`,
neither a rational square. With `#M17(ℚ)_tors ∣ 4` (reduction mod 3) this gives
`M17(ℚ)_tors = {0, T2}`. A rank-one criterion (`sup_torsion_eq_top_of_forall_prime_nsmul_ne`:
`g` generates modulo torsion if `qy ≠ g + t` for all primes `q`, points `y`, torsion `t`) then
needs `Pm17` and `Pm17 + T2 = (48, −340)` not 2-divisible (both have order 4 in `M17(𝔽₃) ≅ ℤ/4`)
and `Pm17` not `q`-divisible for `q ≥ 3` (the corpus's height bound `nsmul_ne_Pm17`).

**`Ш(M17)[2]`** (`ShaTwo17.lean`). On the model `Y² = X(X² − 60X + 1156)` (`x = X − 20`), the
2-Selmer group lies in `ℚˣ/ℚˣ² × K₁ˣ/K₁ˣ²`, `K₁ = ℚ(i)`, `i = (T − 30)/16`, and the norm condition
makes the `K₁`-component determine the class. The template is the corpus's 2-Selmer computation for
`17a1` (`GenusOneBSD/Selmer17a1.lean`), transported by the field isomorphism `K₁ ≃ ℚ[T]/(T² + 30T + 289)`:
classes unramified outside `{2, 17}` lie in `⟨i, 1 + i, 4 + i, 4 − i⟩`. Since `−2` is a square in
`ℚ₁₇`, `M17 ≅ 17a1` over `ℚ₁₇`, and the embedding `i ↦ i₁₇` (`i₁₇² = −1`, `i₁₇ ≡ 4 mod 17`) sends
the `K₁`-component of every local point to a square: `1 + i ↦ 5` (non-square) and `4 − i`
(valuation 1) are excluded, so `#Sel₂ ≤ 4 = 2^{rank} · #M17(ℚ)[2]`, and the descent sequence
(`S51.ShaTwo.sha_torsionBy_two_eq_bot`) gives `Ш[2] = 0`. No 2-adic condition is needed, in contrast
to `17a1` (rank 0), where the 2-adic condition cuts `Sel₂` to order 2.

**`Ш(M19)[2]`** (`ShaTwo19.lean`). `M19` is its own model `Y² = f(X)`,
`f = X³ − 2X² − 36X + 118`, `disc f = −2²·19³`. The étale algebra `ℚ[T]/(f)` is the cubic field of
`GenusOneBSD/Cubic76.lean` (`θ = (4T² + 9T − 120)/19`, `θ³ + 2θ² + 4θ + 2 = 0`, `T = −4θ² − 5θ − 8`):
class number 1, unit rank 1, `(2) = (θ)³`. Since `v₁₉(disc f) = 3`, TauCeti's criterion gives even
valuations only outside `{2, 19}`, and `(19) = 𝔭²𝔮` with `𝔭 = (θ + 3)`, `𝔮 = (4θ + 3)`,
`(θ + 3)²(4θ + 3) = 19(θ + 1)²`. The prime `𝔮` is the completion `ev : T ↦ e`, `e ≡ 3 (mod 19)` the
simple root of `f` in `ℤ₁₉` (Hensel from `θ_𝔮 ≡ 4`). On `M19(ℚ₁₉)` the valuation of `x − e` is even:
`f = (X − e)h` with `h ≡ (X − 9)² (mod 19)` and `h(e) = f′(e)` a unit, so either `v(x) < 0` and
`v(x) = v(x − e)` is even, or `x − e` is a unit, or `h(x)` is a unit and `v(x − e) = v(y²)`; at
`x = e` the Kummer image is `f′(e)`. A lemma on additive functions vanishing off two principal
primes (`additive_eq_of_two_primes`), applied to `v₁₉ ∘ N` and `v₁₉ ∘ ev`, turns square norm and even
`ev`-valuation into even valuations at `𝔭` and `𝔮`; at `(θ)` square norm suffices. So
`Sel₂ ⊆ A(∅, 2) = ⟨−1, θ + 1⟩` (order 4), and `N(−1) = −1` leaves `#Sel₂ ≤ 2`. Rank one gives
`#Sel₂ = 2`, `M19(ℚ)[2] = 0` and `Ш(M19)[2] = 0`. As for `M17`, no condition at `ℚ₂` or `ℝ` is used.

**37a1 from the general certificate** (`Deriv37.lean`). `newform37` has Fricke sign `+1`
(`frickeSign_newform37`), i.e. `f(−1/(37z)) = 37z²f(z)` (`newform37_frickeGL_smul`), and its
coefficients are those of 37a1 (`EichlerShimura37.modularity_E37Q`), so `|aₘ| ≤ m²` by Hasse. At
level 37, `x = 2π/√37 = 1.0329…` is large, and the certificate needs only `a₁ = 1`, `a₂ = −2`:
`J(x) ≥ 0.18721` (true `0.20102…`), `2J(2x) ≤ 0.0595`, tail `Σ_{m≥3} m² J(m x) ≤ 0.0657`. Since
`x > 1`, `e^{−x}` is enclosed as `(e^{−x/2})²` (Taylor at `x/2`). The file gives the three
statements of `BSDLadder/Rank37Derivative.lean` (`deriv_L_newform37_ne_zero`,
`analyticOrderAt_L_newform37`, `analyticRank_newform37`) under the names `…_cert`; their types are
equal by `rfl`. Line counts: `Rank37Derivative.lean` 496 lines (with `Rank37Integrals.lean`, 267
lines, for `J`); `Deriv37.lean` 241 lines (header 41, Fricke relation and coefficients 41, enclosures, bounds and
`cert37` 117, the three statements and the exact derivative 42), on top of the general `DerivSeries.lean` (534) and `JBounds.lean` (272),
which also serve `M17` and `M19`. Retiring `Rank37Derivative.lean` needs two moves first:
`DerivSeries.lean` imports it (through `Rank389Factor.lean`, for the generic
`Rank389.hasDerivAt_L_one_of_eq_zero`, `levelFactor_one`, `L_eq_mul_levelFactor`, and directly for
`Rank37.continuousOn_resToImagAxis`), and `modularity_E37Q` sits in `EichlerShimura37.lean`, which
imports `Rank37Clause.lean`, which imports `Rank37Derivative.lean`. The generic lemmas and the
modularity of 37a1 do not depend on the old certificate, so both moves are file splits.

## 4. What remains

1. **The full BSD formula.** PARI gives `L′(M, 1)/(Ω c R/T²) = 1` to 37 digits for both curves
   (script), i.e. `#Ш_an = 1`. The Lean side has `Ш(M17)[p] = 0` for every prime `p` and
   `Ш(M19)[p] = 0` for every prime `p ≠ 3`; the regulator, the real period, the finiteness of `Ш`
   and `Ш(M19)[3]` remain.
2. **Retiring `Rank37Derivative.lean`** (reviewer's decision, 15 Dec 2026: not done; most of the file is general lemmas used by the 389 chain, 37b and `DerivSeries`, so only the level-37 certificate would go). The two file splits of §3 (the generic lemmas of
   `Rank389Factor.lean` and `Rank37.continuousOn_resToImagAxis`; the modularity of 37a1 out of
   `Rank37Clause.lean`), then `Rank37Clause.lean`, `Rank389Factor.lean` and
   `GrossZagier/SiegelMetaplecticBSD.lean` read the `…_cert` statements of `Deriv37.lean`.
   `Rank389Factor.deriv_L_newform37` (`L′ = 2x·S37`) has the analogue `deriv_L_newform37_eq_cert`
   with the coefficients of 37a1 in place of those of the theta series.
3. **`Ш(M19)[3]`.** Kolyvagin's theorem in the corpus needs `ρ̄_{E,3}` surjective, which fails for
   `19a1` (rational 3-torsion). The odd-degree descent of 1.293 does not apply as it is: its
   Direction A (`selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny`) needs a
   rational kernel point `P₀ ∈ E₁(ℚ)` and `|Δᵢ| = N^{kᵢ}` with `N` prime. The class of `M19` is
   `{M19, W₁, W₂}` (3-isogenies `M19 — W₁`, `M19 — W₂`, a 9-isogeny `W₁ — W₂`), the twists by `−8`
   of `{19a1, 19a2, 19a3}`; no curve in it has a rational 3-torsion point, the levels are
   `2⁶·19`, and both kernels are twisted: for `φ : W₂ → M19`, `W₂ : y² = x³ − 2x² + 4x − 2`
   (`Δ = −2⁶·19`, `c₁₉ = 1`; the twist of 19a3), `ker φ = {O, (0, ±√−2)} ≅ ℤ/3 ⊗ χ₋₈ ≅ μ₃ ⊗ χ₂₄` and
   `ker φ̂ ≅ μ₃ ⊗ χ₋₈`. In Cohen–Pazuki form `M19 : y² = X³ − 2(4X − 19)²` (`X = x + 10`). No
   statement in 1.293 moves `Ш` across an isogeny either, and none would help, since no curve in
   the class has a known `Ш[3]`. A twisted Direction A, with the numerical facts in the script
   (item 11):
   * **(P1) The isogeny over `ℚ`.** TauCeti's `veluIsogeny` needs a subgroup of `W(ℚ)`;
     `Velu/Descent.lean` descends the quotient curve of a Galois-stable kernel, not the isogeny.
     Needed: `φ : W₂ → M19` over `ℚ` (Vélu's `X`, `Y` are fixed by `Gal(ℚ(√−2)/ℚ)`,
     `functionFieldGaloisAction_veluX/Y`), `deg φ = 3`, `φ*ω = ω` on the right model.
   * **(P2) Twisted Kummer theory.** For a quadratic field `F` with character `ψ`, `√−3 ∉ F`:
     restriction `H¹(ℚ, μ₃ ⊗ ψ) → H¹(F, μ₃) = Fˣ/Fˣ³` is injective (inflation–restriction,
     `(μ₃ ⊗ ψ)^{G_F} = μ₃(F) = 1`; TauCeti's `ClassFieldTheory.kummerEquiv`), compatibly with the
     completions. Over `F₂ = ℚ(√−2)` the Weil pairing with `(0, √−2)` identifies `ker φ̂` with `μ₃`;
     over `F₁ = ℚ(√6)`, `ker φ ≅ μ₃` (`χ₋₈ = χ₋₃` on `G_{F₁}`). At 2 both `H¹(ℚ₂, ·)` vanish
     (`√−2, √6 ∉ ℚ₂`), and `H¹(ℝ, ·) = 0`.
   * **(P3) Arithmetic.** `h(ℚ(√−2)) = h(ℚ(√6)) = 1`; units `±1` and `±(5 + 2√6)^ℤ`;
     `3 = (1 + √−2)(1 − √−2)`, `19 = (1 + 3√−2)(1 − 3√−2) = (5 + √6)(5 − √6)`, `2` and `3`
     ramified in `ℚ(√6)`. Kummer classes unramified outside `{3, 19}` whose norm is a cube:
     `⟨(1 + √−2)/(1 − √−2), (1 + 3√−2)/(1 − 3√−2)⟩` for `φ̂`, `⟨5 + 2√6, (5 + √6)/(5 − √6)⟩` for
     `φ`, each of order 9 modulo cubes.
   * **(P4) Local facts.** `Sel_φ̂(M19) = 0`: the local condition of `φ̂` at 19 is 0 (index product
     formula with `c₁₉(M19)/c₁₉(W₂) = 3`, as in Direction A), and the first group injects into
     `ℚ₁₉ˣ/ℚ₁₉ˣ³` (`v₁₉`, and `(1 + 6)/(1 − 6) ≡ 10` is not a cube mod 19). `#Sel_φ(W₂) ≤ 3`: the
     second group injects into `ℚ₃(√6)ˣ/cubes` (PARI's `nfislocalpower`; in Lean a congruence
     modulo `9` in `ℤ[√6]`), so the `φ`-Selmer group strict at 3 is 0, and TauCeti's orthogonality
     bound at `S = {3}` with `[H¹(ℚ₃) : H¹_φ̂(ℚ₃)] ≤ 3` (Kummer ratio 1 at 3) gives `#Sel_φ ≤ 3`.
   * **Assembly.** `#Sel₃(M19) ≤ #Sel_φ̂(M19)·#Sel_φ(W₂) ≤ 3` (`Szpiro.ShaFive`'s
     `card_selmerGroup_degree_le`, as in `ShaThree19.lean`), and `#Sel₃ = 3^{rank}·#M19(ℚ)[3]·#Ш[3]`
     with rank 1 gives `Ш(M19)[3] = 0`.
   (P1) and (P2) are general (any Galois-stable kernel of prime order; any quadratic `ψ`), (P3) and
   (P4) finite computations; the size is that of `GenusOneBSD/ShaThree19*.lean` (1856 lines) plus
   (P1) and (P2), about 2000 lines in all.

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
* H. Cohen and F. Pazuki, *Elementary 3-descent with a 3-isogeny*, Acta Arith. 140 (2009)
  (recalled): the normal form `y² = x³ + D(ax + b)²` and the Selmer groups of a 3-isogeny with
  kernel `{O, (0, ±b√D)}` inside `ℚ(√D)ˣ/cubes` and `ℚ(√−3D)ˣ/cubes`.
