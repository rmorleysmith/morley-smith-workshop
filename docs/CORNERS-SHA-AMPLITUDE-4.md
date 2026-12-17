# Ш as a squared lattice amplitude, round four

Rounds one to three (STRUCTURES 1.340, 1.343, 1.347; `docs/CORNERS-SHA-AMPLITUDE.md`,
`-2.md`, `-3.md`) proved the package

  `BSD(E^D) ∧ Ш finite ⟺ rank E^D(ℚ) = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = κ_E t_D² λ(D)`

at `11a1`, `17a1` and `19a1` from the five inputs of `GrossTwistInputs`. Round four takes it to
the five remaining curves of the 3503-pair table: `67a1`, `73a1`, `89b1`, `109a1`, `113a1`. It
also covers `D ≡ 4 (mod 8)` at `17a1` and `19a1`. All modules are in
`tau-track/TauTrack/Corners/ShaAmplitude/`.

| module | content |
|--------|---------|
| `Certify` | signed series bound, rational certificates for `L` and `Ω⁻`, `petersson_of_lt` |
| `Petersson67`, `73`, `89`, `109`, `113` | the Petersson identity at each curve, no hypothesis |
| `Package67`, `73`, `89`, `109`, `113` | inputs, BSD equivalence, listed `D`, corners |
| `TwistEven1719` | `D = 4m` at 17 and 19: minimality at `2`, BSD equivalence, `D = −4` at 19 |

## 1. The lattice index, certified (`Certify`)

The argument of `Lattice17` applies to any period bridge `B : PeriodBridge N W` with `Δ(W) < 0`
(`petersson_of_lt`). For one discriminant `D₀` prime to `N`:

1. `i √|D₀| L(f ⊗ χ_{D₀}, 1)` lies in the period lattice of `W` (`I_mul_sqrt_mul_L_twist_mem`), whose
   purely imaginary elements are `ℤ · iΩ⁻` (`negOnePeriod_spec`). So `√|D₀| L(f ⊗ χ_{D₀}, 1) = k Ω⁻`
   with `k ∈ ℤ`.
2. Gross's formula at `D₀`, `√|D₀| L(f, 1) L(f ⊗ χ_{D₀}, 1) = 2π² ⟨f, f⟩ c`, with `L(f, 1) = qΩ`,
   `q > 0`, `c > 0` and `⟨f, f⟩ > 0`, makes `k ≥ 1`.
3. A certified inequality `√|D₀| L(f ⊗ χ_{D₀}, 1) < 2Ω⁻` makes `k = 1`.

Then `8π² ⟨f, f⟩ = (4q/c) Ω Ω⁻`. The inequality in step 3 is two rational certificates.

* **The central value from above, with signs** (`L_one_le_signed`, `L_le_of_cert`). For root number
  `+1`, `L(F, 1) = 2 Σ aₘ e^{−mx}/m` with `x = 2π/√N'` (`RankLadder.iteratedDeriv_L_eq_series`), so
  `L(F, 1) ≤ 2 Σ_{m ≤ M} aₘ e^{−mx}/m + (4/x) r^{M+1}/(1 − r)`, `r = e^{−x/2}`. The sum keeps the
  signs of the coefficients: `upperSum` uses `q_h ≥ e^{−x}` on positive terms and `q_l ≤ e^{−x}` on
  negative ones. The enclosures come from `x_l² N' ≤ 4 · 3.141592²`, `4 · 3.141593² ≤ x_h² N'`
  (`le_xN_of`, `xN_le_of`) and Taylor's bound of degree 8 (`exp_mem_expLo_expHi`, from
  `Real.exp_bound`). The coefficients are the corpus tables `an67`, …, `an113` times
  `χ_{D₀}(m)`.
* **`Ω⁻` from below by pieces** (`realPeriod_ge_of_cert`, `negOnePeriod_ge_of_cert`). For
  `Ψ₂Sq = 4x³ + βx² + γx + δ` (the twist by `−1` has `β = −b₂`, `γ = 2b₄`, `δ = −b₆`), a list of
  breakpoints `bᵢ` and rationals `sᵢ` with `0 < cubicLo ≤ Ψ₂Sq ≤ cubicHi ≤ sᵢ²` on each piece
  (Taylor's expansion at the midpoint, `cubic_bounds`), and a cubic tail
  `Ψ₂Sq(x) ≤ C (x − s)³` beyond the last breakpoint, give
  `Ω⁻ ≥ 2 Σ (bᵢ − b_{i−1})/sᵢ + 4/t`. All conditions are Boolean functions over `ℚ`
  (`piecesOK`, `tailOK`), checked by `decide +kernel`.

The certificates were produced by `scripts/numerics/corners/sha_amplitude/certify_levels.py`
(exact rational arithmetic, the same definitions as `Certify`, every inequality asserted) and
written into Lean by `gen_petersson_lean.py`.

| curve | `D₀` | `N'` | terms | pieces | `√|D₀| L ≤` | `2Ω⁻ ≥` | `L(E,1)/Ω` | `t_{D₀}²/P` |
|-------|------|------|-------|--------|-------------|---------|------------|-------------|
| 67a1 | −4 | 1072 | 120 | 48 | 6.064 | 10.368 | 1 | 4/5 |
| 73a1 | −7 | 3577 | 222 | 23 | 2.809 | 4.976 | 1/2 | 4/6 |
| 89b1 | −3 | 801 | 100 | 21 | 2.189 | 3.977 | 1/2 | 4/10 |
| 109a1 | −11 | 13189 | 348 | 44 | 6.585 | 10.201 | 1 | 4/4 |
| 113a1 | −3 | 1017 | 110 | 26 | 2.865 | 5.139 | 1/2 | 4/12 |

At 109 the corpus table stops at `m = 348`, so the tail term is about `0.19`; the margin is still
wide.

## 2. The Petersson identity at five curves (`Petersson67`, …, `Petersson113`)

With no hypothesis:

* `petersson67 : 8π² ⟨f, f⟩ = 5 · Ω(67a1) · Ω⁻(67a1)`,
* `petersson73 : 8π² ⟨f, f⟩ = 3 · Ω(73a1) · Ω⁻(73a1)`,
* `petersson89 : 8π² ⟨f, f⟩ = 5 · Ω(89b1) · Ω⁻(89b1)`,
* `petersson109 : 8π² ⟨f, f⟩ = 4 · Ω(109a1) · Ω⁻(109a1)`,
* `petersson113 : 8π² ⟨f, f⟩ = 6 · Ω(113a1) · Ω⁻(113a1)`,

and `√|D₀| L(f ⊗ χ_{D₀}, 1) = Ω⁻` at each `D₀` (`sqrt_mul_L_twist{N}_D0`). The coefficient
`4q/c` equals `deg φ` at each curve: this is Zagier's identity (1985) with Manin constant `1`.

Inputs taken from the corpus: the period bridges `bridge{N}`, the Fricke relations `fricke{N}`
and `FrickeEigen cusp{N} (−1)`, the central-value bounds `L{N}_re_pos`, `L{N}_re_lt_…`, Gross's
formula at `D₀` (a kernel check in `GrossPrime.Q{N}`), and the coefficient tables. Two central values
were derived here, since only `73a1` had one: `L(f, 1) = Ω/2` at `89b1` and `113a1` (two-torsion
point of order 2, `addOrderOf_T₀{N}`) and `L(f, 1) = Ω` at `67a1` and `109a1` (`T₀ = 0`), each from
`FrickeRelation.L_one_eq_minimalRealPeriod_div_of_lt` (`L_cusp{N}_one`).

## 3. The package at five curves (`Package67`, …, `Package113`)

| curve | `deg φ` | `#tors` | `L(E,1)/Ω` | `P = ⟨ψ, ψ⟩` | Mestre |
|-------|---------|---------|------------|--------------|--------|
| 67a1 | 5 | 1 | 1 | 5 | `5 = 5 · 1` |
| 73a1 | 3 | 2 | 1/2 | 6 | `6 = 3 · 2` |
| 89b1 | 5 | 2 | 1/2 | 10 | `10 = 5 · 2` |
| 109a1 | 4 | 1 | 1 | 4 | `4 = 4 · 1` |
| 113a1 | 6 | 2 | 1/2 | 12 | `12 = 6 · 2` |

`κ_E = 1/2` at all five, and `λ(D) = 1/2` for odd `D` (the twist model `E.quadraticTwistOf t n`,
`t² − 4n = D`, is globally minimal: `isGlobalMinimal_twist{N}`, from `p⁶ ∤ Δ = −N` or `−N²`).

* `inputs{N}`: all five inputs of `GrossTwistInputs`, Gross's Proposition 6.4 for `c_D` being the
  only hypothesis (through `GrossPrime.Q{N}.gross_formula_{N}`).
* `LFunction_twist{N}`, `hcoeff_twist{N}`: `aₙ(E^D) = χ_D(n) aₙ(E)` for odd fundamental `D` prime
  to `N` (`LFunction_twist_odd`; Frobenius traces at `2` by `decide +kernel`).
* **`birchSwinnertonDyer_twist{N}_iff`**: for every odd negative fundamental `D` with
  `χ_D(N) = −1` and `t_D ≠ 0`, given `GrossProp64 N latAll{N} hD (grossPoint w{N} (emb{N} D))`,
  and every `t, n ∈ ℤ` with `t² − 4n = D`:

    `BSD(E^D) ∧ Ш finite ⟺ rank E^D(ℚ) = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = t_D²/4`.

* **Unconditional instances** (`birchSwinnertonDyer_{N}_<D>_iff`), at every odd listed `D` with
  `t_D ≠ 0` (Prop. 6.4 is a kernel check in the corpus there). The right side agrees with PARI's
  `#Ш_an · ∏ c_p / #tors²` at every row of `sha_amplitude_table.tsv`.

| curve | `D` (right side `1`) | right side `≠ 1` |
|-------|----------------------|------------------|
| 67a1 | −19, −23, −47, −59, −107, −127 | −71 (`4`), −103 (`16`) |
| 73a1 | −7, −11, −43, −47, −83, −103, −107, −131 | −31 (`9`), −59 (`9`) |
| 89b1 | −3, −7, −19, −31, −43, −59, −103 | −23 (`9`), −83 (`9`), −127 (`9`) |
| 109a1 | −11, −19, −23, −47, −103, −107, −127 | −79 (`4`) |
| 113a1 | −3, −19, −23, −43, −47, −67, −79, −103 | −59 (`9`), −71 (`9`), −107 (`9`) |

  That is 49 discriminants. The listed `D` with `t_D = 0` (`−83`, `−131` at 67; `−59`, `−67` at
  109) are excluded: PARI's analytic rank is `2` there.

## 4. Corners

`birchSwinnertonDyer_corner{N}_iff`, from `corner_amplitude`: if the embeddings of `O_D` all land
in one class `c` with `ψ_c ≠ 0` and Eichler's relation `Σ e_i u/(2w_i) = h(D)` holds, then
`t_D u = 2ψ_c w_c h(D)` and the BSD quotient is `(ψ_c w_c h(D)/u)²`.

The weights `w_c > 1` are: `w₀ = 2` at 67 (`w67 = (2,1,1,1,1,1)`), `w₀ = 3` at 89 and 113; all
weights are `1` at 73 and 109. The instances (`corner{N}_<D>`, each with `h(D) = 1` checked by
`decide +kernel` and Eichler's relation checked numerically) are the listed `D` at which `e(D)` sits
on one class:

* weight `3`: `89b1` and `113a1` at `D = −3` (`u = 3`): `(1 · 3 · 1/3)² = 1`;
* weight `1`: 89 at `−7`, `−19`, `−43`; 113 at `−19`, `−43`, `−67`; 73 at `−7`, `−11`, `−43`;
  109 at `−11`, `−19`; 67 at `−19`.

## 5. `D ≡ 4 (mod 8)` at 17 and 19 (`TwistEven1719`)

For a negative fundamental `D = 4m` (`m ≡ 3 mod 4`, squarefree) the twist model
`E.quadraticTwistOf 0 (−m)` is

  `W₄¹⁷(m) : y² = x³ − 3m x² − 8m² x − 880m³`,   `Δ = −2¹² · 17⁴ · m⁶`,
  `W₄¹⁹(m) : y² = x³ + 4m x² − 144m² x − 944m³`,  `Δ = −2¹² · 19³ · m⁶`.

* `two_adic_obstruction17`, `two_adic_obstruction19`: over any domain in which `2` is prime, no
  `r, s, t` give `4 ∣ a₂'`, `8 ∣ a₃'` and `64 ∣ a₆'`. At 19 the argument is that of `11a1`
  (`2 ∣ r`, `2 ∣ s`, `4 ∣ r`, then `t'² ≡ 3 mod 4`). At 17 it splits: if `2 ∣ r` then `4 ∣ r` and
  `s² ≡ 3 mod 4`; if `2 ∣ r − 3m` then `r ≡ m mod 4` and `2 ∣ 445 m³`.
* `isGlobalMinimal_twist17_four`, `isGlobalMinimal_twist19_four`: the twist model is globally
  minimal (`u = 1`), although `2¹² ∣ Δ`. Minimal at `2` by the obstruction, both over
  `ℤ_(2)` and over the `2`-adic integers (`isMinimal_W4_two`, `isMinimal_W4_adic_two`), and at
  odd primes because `p² ∤ m`.
* `LFunction_twist17_four`, `LFunction_twist19_four`: `aₙ(E^D) = χ_D(n) aₙ(E)` for every `n`.
  At `2` the reduction is additive (`2 ∣ Δ`, `2 ∣ c₄` for the minimal model), so
  `a_{2^{e+1}}(E^D) = 0` (TauCeti's `LFunction_rat_of_isMinimal`). The rest is
  `LFunction_twist_of_two` of `TwistEven11`.
* **`birchSwinnertonDyer_twist17_four_iff`, `birchSwinnertonDyer_twist19_four_iff`**: for every
  negative fundamental `D = 4m`, `m` odd, with `χ_D(N) = −1` and `t_D ≠ 0`, given
  `GrossProp64` for `c_D`:

    `BSD(E^D) ∧ Ш finite ⟺ rank E^D(ℚ) = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = t_D²/4`.

  The inputs `inputs17`, `inputs19` of `Package1719` hold for every `D`. Only the coefficient
  identity and the minimal model depend on the parity of `D`.
* **`birchSwinnertonDyer_19_neg_four_iff`** (no hypothesis): Prop. 6.4 at `D = −4` is a kernel
  check (`GrossPrime.Q19.prop64_19_neg_four`), `t_{−4} = 2`, and for
  `E^{−4} = E19Q.quadraticTwistOf 0 1`:
  `BSD ∧ Ш finite ⟺ rank = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = 1`. PARI gives `#Ш = 1`,
  `∏ c_p = 1`, `#tors = 1`.

## 6. What did not close

* **`37b1`** (`Δ > 0`, `deg φ = 2`). The reduction is in the corpus. `Linkups.GrossPeriods`
  gives `⟨f_b, f_b⟩ = (3/2π) L(f_b, 1) Ω_b` and `√|D| L(f_b ⊗ χ_D, 1) = 2π Ω_b m(D)²` for every
  `D`, with `Ω_b = Y₇ − Y₂/2` a combination of Manin symbols. With `L(f_b, 1) = Ω/3`
  (`Bridge37b`), the identity `8π² ⟨f_b, f_b⟩ = Ω Ω⁻` is equivalent to `4π Ω_b = Ω⁻`. The lattice
  argument would run as follows. `Bridge37b.bridge37b` is a period bridge, so
  `I_mul_sqrt_mul_L_twist_mem` puts `i √8 L(f_b ⊗ χ₋₈, 1) = 8πi Ω_b` in the period lattice. For
  `Δ > 0` the lattice is rectangular, and its purely imaginary elements should be `ℤ · iΩ⁻/2`; that
  lemma is not written. With it, `8π Ω_b = k Ω⁻/2` with `k ∈ ℤ`, and PARI gives `k = 4`
  (`√8 L(E^{−8}, 1) = 7.0705…`, `Ω⁻/2 = 1.7676…`). **Pinning `k = 4` needs a two-sided bound.**
  `Certify` gives only an upper bound for `L` and a lower bound for `Ω⁻`. The missing pieces are a
  lower bound for `L(f_b ⊗ χ₋₈, 1)` (a `lowerSum` analogue of `L_le_of_cert`) and an upper bound
  for `Ω⁻(37b1)`. For the second, `Bridge37b.PeriodBounds` proves `ω ≤ 3/2` for the real period
  and would have to be redone for the twist by `−1`. TauCeti's
  `realPeriod_eq_two_mul_pi_div_agm_of_three_real_roots` is another route. A shorter route would
  express `Y₇` through `Bridge37b.period_mem_periodLattice37b` (`2πi ∫_{i∞}^{γ i∞} f ∈ Λ` for
  `γ ∈ Γ₀(37)`) and `∫₀^{i∞} f = −Y₂/3`. Then `2π Ω_b ∈ ℤ · Ω⁻/2`, and the index `1` follows from
  the one-sided bound `√8 L(f_b ⊗ χ₋₈, 1) < 4 Ω⁻`. Neither was done. Gross's formula
  (`gross_definite_formula_37b`), `L(f_b, 1) = Ω/3` and the twist rule (`Δ = 37³`) are available.
  So the BSD equivalence at 37b for every odd `D` waits on `4π Ω_b = Ω⁻` alone.
* **`8 ∣ D` at 17 and 19.** The twist model has `v₂(Δ) = 18` and is not minimal. A scaled model
  (`W₈` at 11) and its minimality are needed, with `|u_D|` read off the scaling. PARI gives
  `λ(D) = 1/4` at 19 (`|u_D| = 2`). At 17 it gives `λ(D) = 1/2`, so there the bookkeeping of
  `Ω⁻` against the minimal model is different. Not written.
* **Unconditional instances for even `D` other than `−4` at 19.** Prop. 6.4 is a kernel check in
  the corpus only at `−4` and at the listed prime `|D|`. The even `D` at 17 (`−20`, `−116`, `−148`)
  and `−20`, `−68` at 19 need new checks at composite `|D|`.
* **Corner instances outside the listed `D`** (for example `67a1` at `−163` and `−1411`, `89b1` at
  `−148` and `−163`). Each needs a new kernel check of Gross's Proposition 6.4 at that `D`, as
  `Gross17m643` did at `−643`. The weight-2 corner of `67a1` is in range only at `D = −4`, which is
  even. There `D = 4m` with `m = −1`, but the even-`D` package was written only at 17 and 19.

## Named hypotheses

* `GrossPrime.GrossProp64` (Gross 1987, Prop. 6.4, for the Gross point `c_D`) in
  `birchSwinnertonDyer_twist{N}_iff`, `birchSwinnertonDyer_corner{N}_iff` and
  `birchSwinnertonDyer_twist{17,19}_four_iff`. It is a kernel check at every listed `D` and at
  `D = −4` for 19, so the instances have no hypothesis.
* Eichler's relation (Eichler 1955; Gross 1987, §1) in `birchSwinnertonDyer_corner{N}_iff`. It is
  checked numerically at each instance.

No other hypotheses. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only, on
34 headline theorems:

* the five `petersson{N}`;
* the five `birchSwinnertonDyer_twist{N}_iff`;
* five unconditional instances with right side `≠ 1`;
* the corner theorem and four corner instances;
* `L_cusp89_one` and `sqrt_mul_L_twist67_D0`;
* `L_le_of_cert`, `negOnePeriod_ge_of_cert` and `petersson_of_lt`;
* the two obstructions, the two minimality and two coefficient theorems at even `D`;
* `birchSwinnertonDyer_twist{17,19}_four_iff` and `birchSwinnertonDyer_19_neg_four_iff`.

There is no `sorry`, `axiom` or `native_decide`.

## Builds

Clean build of the twelve new modules, one module per call, under
`systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0`, `LEAN_NUM_THREADS=2`. Peak memory per
module: `Certify` 1.18 GB, `Petersson67` 1.13, `Petersson73` 1.31, `Petersson89` 1.09,
`Petersson109` 1.68, `Petersson113` 1.12, `Package67` 1.07, `Package73` 1.08, `Package89` 1.12,
`Package109` 1.09, `Package113` 1.15, `TwistEven1719` 1.18. The first build of `Package113` (with
the corpus's `Q113GrossPrimeD` not yet built) peaked at 4.16 GB, and `Petersson109` with its
dependencies at 4.58 GB.

The modules contain 407 declarations. Classical links (recalled): B. Gross (1987); D. Zagier
(1985); J.-F. Mestre (1986); M. Eichler (1955); J. Cremona,
*Algorithms for modular elliptic curves*, §2.13. No novelty is claimed.
