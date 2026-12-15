# The twists of 17a1 and 19a1 by −8: rank one, Ш[p] and the analytic side of BSD

Lean folder: `tau-track/TauTrack/TwistFamily/` (seven files, branch `deep/twist-family`).
Script: `scripts/numerics/twist_family_check.py` (56 exact checks). Date: 15 December 2026.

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

## 4. What remains

1. **`L′(f ⊗ χ₋₈, 1) ≠ 0` at conductors 1088 and 1216.** Numerically
   `L′(M17, 1) = 2.52502615795744…` and `L′(M19, 1) = 1.73902464362729…` (PARI). The corpus's
   certified derivative (`BSDLadder/Rank37Derivative.lean`) is written for `newform37`; at
   `x = 2π/√1216 ≈ 0.18` the series `2Σ aₙ/n · E₁(2πn/√N)` needs about 150–200 terms and a
   coefficient bound of Hasse type (`|aₙ| ≤ d(n)√n`) in place of the `(2m+1)⁴` bound used at 37.
   This is the only input of `weakBSD_M19_of_deriv_ne_zero`.
2. **The Euler factor of `M17` at 2.** `v₂(Δ) = 18`, `v₂(c₄) = 6`, `v₂(c₆) = 9`; the model is
   minimal at 2 (type `I₈*`), but TauCeti's minimality criteria cover only `v(Δ) < 12` and
   `v(c₄) = 0`. A proof of minimality at 2 (no change of variables with `u = 2` makes the model
   integral: a finite congruence check modulo `2⁶` on `r, s, t`), together with TauCeti's
   `localPolynomial_eq_one_of_hasAdditiveReduction`, would discharge the hypothesis
   `∀ e, (M17⁄ℚ).LFunction (2^(e+1)) = 0` of `LFunction_M17_of_two` and the results after it.
3. **`Ш[2]` and `Ш[3]`.** Kolyvagin's theorem in the corpus needs `p` odd and `ρ̄_{E,p}` surjective;
   `Ш(M19/ℚ)[3]` is not covered because `19a1` has a rational 3-torsion point. PARI's analytic
   order `#Ш_an = 1` for both twists.
4. **Exact generator of `M17(ℚ)`.** `M17(ℚ) = ℤ·Pm17 ⊕ ℤ/2·(−20, 0)` (PARI saturation). The Lean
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
  Tamagawa numbers in the table.
