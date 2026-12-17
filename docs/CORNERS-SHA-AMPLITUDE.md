# The order of `Ш` as a squared lattice amplitude, across twist families (17 Dec 2026)

Lane `amplitude-sha`. STRUCTURES 1.251 conjectures that the lattice identities of the corpus and Tate's form of the
Birch–Swinnerton-Dyer formula describe the same thing. This file takes that statement across whole families of quadratic
twists: for eight curves of prime conductor and every inert discriminant `D` with `|D| ≤ 3000`, the order of `Ш(E^D)` is
the square of the amplitude of Gross's point, up to Tamagawa numbers, torsion and one `2`-adic factor. It records the
exact formula, the classical derivation, the numerical range, and the Lean statements.

Status tags are those of `docs/CORNERS-KEY-FACTS.md`.

## 1. The formula

Let `E/ℚ` be an elliptic curve of prime conductor `N` with root number `+1` and `L(E, 1) ≠ 0`. Let `D < 0` be a
fundamental discriminant with `χ_D(N) = −1`, so `N` is inert in `ℚ(√D)`. Write:

- `O_1, …, O_h` for the maximal orders of the quaternion algebra ramified at `N` and `∞`, and `w_i = |O_i^×|/2`;
- `ψ = (ψ_i)` for the primitive integral Brandt eigenvector of `E` (TernarySplit `psi{N}_0`);
- `e_i(D) = #{y ∈ ℤ³ : yᵀ S_i y = |D|}` for the representation numbers of the ternary forms `S_i` of the `O_i`, which
  count all embeddings `O_D → O_i`;
- `t_D = Σ_i ψ_i e_i(D)` for the amplitude of Gross's point, and `s_D = t_D / 2`, an integer because `y ↦ −y` pairs the
  representations.

**Formula** `[script]`, for the eight curves of §3 and every `D` in range:

  `#Ш(E^D) · ∏_p c_p(E^D) / #E^D(ℚ)_tors² = κ_E · t_D² · λ(D)`,

where:

- `κ_E = 1 / (2 · #E(ℚ)_tors · Q_E)`, with `Q_E = L(E, 1)/Ω(E) = #Ш(E) ∏ c_p(E) / #E(ℚ)_tors²`;
- `λ(D) = 1 / (2 c_∞(E) |u_D|)`, with `u_D` the scaling factor of a change of variables from the twist model
  `y² = x³ + (b₂D/4)x² + (b₄D²/2)x + b₆D³/4` to a global minimal equation of `E^D`.

At all eight curves `κ_E = 1/2` and `c_∞ = 1`, so the formula reads

  `#Ш(E^D) · ∏_p c_p(E^D) / #E^D(ℚ)_tors² = s_D² / |u_D|`.

**The `2`-adic factor** `[script]`. At every pair in range, `|u_D| = 2` exactly when `8 | D` and `a₂(E)` is even, and
`|u_D| = 1` otherwise. The curves with `a₂(E)` even are `11a1`, `19a1` and `67a1`. So at those three curves
`λ(D) = 1/4` for `D ≡ 0 mod 8` and `λ(D) = 1/2` otherwise, and at the other five curves `λ(D) = 1/2` throughout.

**`κ_E = 1/2`** is the equality `∏ c_p(E) · #Ш(E) = #E(ℚ)_tors` at the eight curves. At each of them `Ш(E)` is trivial
and `c_N(E) = #E(ℚ)_tors`.

## 2. Derivation

There are five inputs. The first four are classical, and the fifth is proved in Lean on this lane.

1. **Gross's formula** `[classical; Lean at the corpus instances]`. This is B. Gross, *Heights and the special values of
   L-series*, CMS Conf. Proc. 7 (1987), Prop. 11.2; corpus STRUCTURES 1.315 and `GrossPrime.gross_formula`:
   `√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 2π² ⟨f, f⟩ · t_D² / ⟨ψ, ψ⟩`, with `⟨ψ, ψ⟩ = Σ w_i ψ_i²`.
2. **Petersson norm and modular degree** `[classical]`. This is D. Zagier, *Modular parametrizations of elliptic
   curves*, Canad. Math. Bull. 28 (1985), with Manin constant `1` (Manin 1972; Edixhoven 1991; Cremona's tables):
   `4π² ⟨f, f⟩ = deg φ_E · vol(ℂ/Λ_E)`. For `Δ(E) < 0`, which holds at all eight curves, `vol(ℂ/Λ_E) = Ω Ω⁻ / 2`, where
   `Ω⁻` is the least positive imaginary period divided by `i`.
3. **`⟨ψ, ψ⟩ = deg φ_E · #E(ℚ)_tors`** `[script]`. This is checked in exact arithmetic at the eight curves. The
   modular degree is computed from the Brandt eigenvector by Mestre's method of graphs (J.-F. Mestre, *La méthode
   des graphes. Exemples et applications*, 1986).
4. **The Birch–Swinnerton-Dyer formula for `E`** `[classical at these curves]`: `L(E, 1) = Ω(E) · Q_E`.
5. **The period relation for the twist** `[Lean]`. The twist model of discriminant `D` has the lattice `Λ_E/√D`, and
   the real period depends only on `b₂, b₄, b₆`. This gives `√|D| · Ω(E^D) = |u_D| · c_∞ · Ω⁻(E)`.

Inputs 1–3 combine to give `√|D| · L(E, 1) · L(E^D, 1) = Ω Ω⁻ t_D² / (4 #E(ℚ)_tors)`. Input 4 then gives
`√|D| · L(E^D, 1) = Ω⁻ t_D² / (4 #E(ℚ)_tors Q_E)`, and input 5 gives `L(E^D, 1)/Ω(E^D) = κ_E t_D² λ(D)`. If `E^D` has
rank `0` and its Birch–Swinnerton-Dyer formula holds (regulator `1`), the left side is
`#Ш(E^D) ∏ c_p(E^D) / #E^D(ℚ)_tors²`. Here `L(E^D, s) = L(f ⊗ χ_D, s)`, because `(D, N) = 1`, so the newform of `E^D`
is the twist of `f`.

On the numerical side, the twisted central value is computed independently of Gross's formula. It comes from Birch's
twisted modular-symbol sum `√|D| · L(E^D, 1) = M_D · Ω⁻(E)`, where
`M_D = −Σ_{a=1}^{|D|−1} χ_D(a) · x⁻({a/|D|, ∞})` (PARI `msfromell(E, −1)`, normalising rational `1` at all eight
curves). The script asserts the exact rational identity `M_D = t_D² / (4 #E(ℚ)_tors Q_E)` at every pair. This is
Gross's formula with inputs 2–4, checked against modular symbols.

## 3. Numerics `[script]`

The scripts are in `scripts/numerics/corners/sha_amplitude/`:

- `sha_amplitude.py` does the computation and the assertions;
- `sha_amplitude_table.tsv` holds one row per pair, with `D`, `t_D`, `M_D`, `u_D`, `λ(D)`, `N(E^D)`, the nontrivial
  `c_p(E^D)`, `#E^D(ℚ)_tors`, `#Ш_an(E^D)`, the analytic rank and `e(D)`.

The computations use PARI/GP 2.19.1 through cypari2. The curves are given by coefficients, and the amplitudes come
from the ternary forms of `TauTrack/TernarySplit`.

| Curve | `[a₁, a₂, a₃, a₄, a₆]` | `w` | `ψ` | `deg φ` | `#tors` | `Q_E` |
|---|---|---|---|---|---|---|
| `11a1` | `[0, −1, 1, −10, −20]` | `[2, 3]` | `[1, −1]` | 1 | 5 | 1/5 |
| `17a1` | `[1, −1, 1, −1, −14]` | `[3, 1]` | `[1, −1]` | 1 | 4 | 1/4 |
| `19a1` | `[0, 1, 1, −9, −15]` | `[2, 1]` | `[1, −1]` | 1 | 3 | 1/3 |
| `67a1` | `[0, 1, 1, −12, −21]` | `[2, 1, 1, 1, 1, 1]` | `[1, 1, 0, 0, −1, −1]` | 5 | 1 | 1 |
| `73a1` | `[1, −1, 0, 4, −3]` | all 1 | `[1, −1, −1, −1, 1, 1]` | 3 | 2 | 1/2 |
| `89b1` | `[1, 1, 0, 4, 5]` | `[3, 1, …, 1]` | `[1, 1, −1, −1, −1, 1, 1, −1]` | 5 | 2 | 1/2 |
| `109a1` | `[1, −1, 0, −8, −7]` | all 1 | `[0, 0, 0, 1, −1, 1, 0, −1, 0]` | 4 | 1 | 1 |
| `113a1` | `[1, 1, 1, 3, −4]` | `[3, 1, …, 1]` | `[1, −1, −1, −1, 1, 1, 1, 1, −1, −1]` | 6 | 2 | 1/2 |

These eight are the curves of the corpus Brandt tables with root number `+1` and `L(E, 1) ≠ 0`. The other curves there
(`43a1`, `53a1`, `61a1`, `89a1`, `163a1`, `197a1`) have root number `−1`.

**Range.** Every negative fundamental `D` with `χ_D(N) = −1` and `|D| ≤ 3000` gives 3503 pairs `(E, D)`.

**Asserted at every pair.** Where a value is a recognised float, the tolerance is stated.

- The conductor of `E^D` is `N·D²`, up to the power of `2` when `D` is even.
- The period relation `√|D| Ω(E^D) = |u_D| Ω⁻(E)` holds (recognised, `10⁻²⁵`).
- The `2`-adic rule for `u_D` holds (exact).
- **`t_D = 0` at 554 pairs, and PARI's analytic rank of `E^D` is `2` at every one.** `M_D = 0` there exactly.
- **At the other 2949 pairs:**
  - Birch's sum matches the `L`-value (recognised, `10⁻²⁰`).
  - The identity `M_D = t_D²/(4 #tors Q_E)` holds exactly.
  - `#Ш_an(E^D) = (L(E^D, 1)/Ω(E^D)) · #tors² / ∏ c_p`, computed from the exact `M_D`, is an integer square.
  - The formula of §1 holds exactly.
  - Cross-check with PARI's `lfun/ellbsd` (recognised, `10⁻¹²`).
- **At every pair:**
  - `∏ c_p(E^D)`, `#E^D(ℚ)_tors` and `u_D` are powers of `2`.
  - The odd part of `#Ш(E^D)` is the square of the odd part of `s_D`.
  - `2 v₂(s_D) = v₂(u_D) + v₂(#Ш) + v₂(∏ c_p) − 2 v₂(#tors)`.

**Headline facts.**

- **Rank two is the zero amplitude.** For example, at `11a1` the zero-amplitude discriminants begin
  `−47, −103, −119, −159, −344, −455, −488, −599, −664, −683` (40 in range). The 554 pairs split by curve as follows:

  | `11a1` | `17a1` | `19a1` | `67a1` | `73a1` | `89b1` | `109a1` | `113a1` |
  |---|---|---|---|---|---|---|---|
  | 40 | 72 | 61 | 74 | 88 | 65 | 79 | 75 |

  The vanishing of `t_D` gives `L(E^D, 1) = 0`, by the theorem side. That the rank is then `2` rather than `0` is the
  conjecture side; PARI's analytic rank is `2` at every one. The corpus has the three Lean instances at level 11
  (`mD11_eq_zero`: `−47, −103, −119`).
- **`#Ш_an` is a perfect square at all 2949 nonvanishing pairs** (Cassels). The values reach `225 = 15²` (at `67a1` and
  `89b1`) and `169 = 13²` (at `11a1`, `67a1` and `113a1`). For example, the distribution at `11a1` is
  `{1: 186, 4: 48, 9: 75, 16: 12, 25: 32, 49: 8, 81: 11, 121: 3, 169: 1}`.
- **Odd primes.** For `ℓ = 3, 5, 7, 11, 13`, `ℓ | s_D` exactly when `ℓ | #Ш(E^D)`. The pair counts are 528, 158, 51, 9
  and 4. No odd prime divides `∏ c_p(E^D)` or `#E^D(ℚ)_tors`.
- **The prime `2`.**
  - `2 | s_D` at 1934 pairs and `2 | #Ш` at 669 pairs; every pair with `2 | #Ш` has `2 | s_D`.
  - The rest of the `2`-part of `s_D²` goes to `∏ c_p(E^D)` (even at 2378 pairs), to `#E^D(ℚ)_tors` (even at 1466),
    and to `u_D`.
  - At each odd prime `p | D` the twist has additive reduction of type `I₀*` (classical), so `c_p ∈ {1, 2, 4}`.

## 4. The corner effect `[script]`

Suppose `|O_D^×| = 2`. Each embedding `O_D → O_i` is then one of `w_i` conjugates under `O_i^×/{±1}`, so
`e_i(D) = w_i m_i`. If Gross's point lies on a single class `c`, Eichler's count gives `m_c = 2h(D)`, so
`s_D = ψ_c w_c h(D)`. The script asserts this for every `D` in range where `e(D)` is supported on one class of weight
`w > 1`. The formula then reads `#Ш · ∏ c_p / #tors² = w_c² h(D)² / |u_D|`, and the factor `w_c²` is shared between
`#Ш` and the Tamagawa numbers.

| Curve | `w_c` | `D` | `h(D)` | `s_D` | `#Ш(E^D)` | `∏ c_p(E^D)` | `#tors` |
|---|---|---|---|---|---|---|---|
| `11a1` | 3 | −67 | 1 | −3 | **9** | 1 | 1 |
| `11a1` | 3 | −235 | 2 | −6 | **9** | 4 | 1 |
| `11a1` | 3 | −427 | 2 | −6 | **9** | 4 | 1 |
| `17a1` | 3 | −643 | 3 | 9 | **81** | 4 | 2 |
| `11a1` | 2 | −91 | 2 | 4 | **4** | 4 | 1 |
| `11a1` | 2 | −163 | 1 | 2 | 1 | 4 | 1 |
| `11a1` | 2 | −232 | 2 | 4 | **4** | 2 | 1 |
| `11a1` | 2 | −499 | 3 | 6 | **9** | 4 | 1 |
| `11a1` | 2 | −595 | 4 | 8 | **16** | 4 | 1 |
| `11a1` | 2 | −907 | 3 | 6 | **9** | 4 | 1 |
| `11a1` | 2 | −1387 | 4 | 8 | **16** | 4 | 1 |
| `11a1` | 2 | −1411 | 4 | 8 | **16** | 4 | 1 |
| `19a1` | 2 | −163 | 1 | 2 | 1 | 4 | 1 |
| `19a1` | 2 | −1051 | 5 | 10 | 25 | 4 | 1 |

**Weight `3`.** When Gross's point lies on the hexagonal class, `w_c² = 9` divides `#Ш` at every instance in range
(4 of 4). More generally, at the four curves with a class of weight `3`, the counts are as follows.

| Curve | pairs with `3 | s_D` | `9 | #Ш` at those pairs |
|---|---|---|
| `11a1` | 86 of 374 | 86 |
| `17a1` | 51 of 356 | 51 |
| `89b1` | 74 of 379 | 74 |
| `113a1` | 52 of 371 | 52 |

**Weight `2`.** Here `w_c² = 4` reaches `#Ш` at 5 of the 8 instances at `11a1`. At the other three, and at both
instances at `19a1`, the factor `4` is absorbed by `c_{|D|}(E^D) = 4`. There are no single-class instances in range at
`67a1`, `89b1` or `113a1`.

## 5. The split side `[script]`

The script is `scripts/numerics/corners/sha_amplitude/heegner_split.py`. The curves are `11a1`, `17a1`, `19a1` and
`37b1`, with every negative fundamental `D` such that `χ_D(N) = +1` and `|D| ≤ 300`. Here `N` splits in `ℚ(√D)`, `E^D`
has root number `−1`, and the Heegner point `y_K` lies in `E(K)^− = E^D(ℚ)`.

For each twist of analytic rank `1`, the script:

1. computes a generator `G` of `E^D(ℚ)/tors` (via `ellrank`, then saturation at the primes `≤ 1000`);
2. computes `#Ш_an(E^D) = L′(E^D, 1)/(c · ĥ(G))`;
3. computes the index `n_D` of PARI's Heegner point `P_D`, recognised from `ĥ(P_D)/ĥ(G)`;
4. asserts `n_D² = #Ш_an(E^D)`.

`P_D` is `y_K` with the Gross–Zagier local factor `c_E u_K ∏_{p|N} c_p(E)` removed. On the split side, then, the integer
that plays the role of `s_D` is the index of the Heegner point. Twists of analytic rank `3` (for example
`37b1 ⊗ χ₋₁₃₉`) are listed separately: there Gross–Zagier makes `y_K` a torsion point.

## 6. Lean

The modules are in `tau-track/TauTrack/Corners/ShaAmplitude/`. Every theorem below prints only `propext`,
`Classical.choice` and `Quot.sound`. Each module builds on its own under the memory cap.

**`Ratio.lean`, `Ratio{11,17,19,67,73,89,109,113}.lean`.** These give the exact ratios of twisted central values.

- `twist_ratio_of_gross`: two instances of Gross's formula and `L(f, 1) ≠ 0` give
  `√|D| · L(f ⊗ χ_D, 1) = (t_D/t_{D₀})² · √|D₀| · L(f ⊗ χ_{D₀}, 1)`.
- 70 instances, `ratio{N}_{tag}`, are generated by `gen_ratio.py`. The generator checks each amplitude against the
  ternary forms. The base discriminants are:

  | `11` | `17` | `19` | `67` | `73` | `89` | `109` | `113` |
  |---|---|---|---|---|---|---|---|
  | −3 | −3 | −4 | −4 | −7 | −3 | −11 | −3 |

- Examples:
  - `ratio11_m67`: `√67 · L(f₁₁ ⊗ χ₋₆₇, 1) = 9 · √3 · L(f₁₁ ⊗ χ₋₃, 1)`;
  - `ratio67_m103`: ratio `16`;
  - `ratio73_m31`: ratio `9`;
  - `ratio89_m23`, `ratio89_m83`, `ratio113_m59`, `ratio113_m71`: ratio `9`.
- The ratio is `0` at `ratio11_m47`, `ratio11_m103`, `ratio19_m23`, `ratio19_m83`, `ratio67_m83`, `ratio67_m131`,
  `ratio109_m59` and `ratio109_m67`.

**`TwistPeriod.lean`.** The period relation for quadratic twists, proved for every Weierstrass curve.

- `realPeriod_eq_of_b`: the real period depends only on `b₂, b₄, b₆`.
- `negOnePeriod W := Ω(W.quadraticTwistOf 0 (1/4))`, the real period of the twist by `−1`.
- `sqrt_mul_realPeriod_quadraticTwistOf`: `√|D| · Ω(E.quadraticTwistOf t n) = Ω⁻(E)` over `ℝ`, for
  `D = t² − 4n < 0`.
- `sqrt_mul_minimalRealPeriod_quadraticTwistOf`: `√|D| · Ω_min(E^D) = |u_C| · Ω⁻(E_ℝ)` over `ℚ`, for any `C` with
  `IsGlobalMinimal ℤ (C • E^D)`.
- `negOnePeriod_baseChange_eq`: for `Δ < 0`, `Ω⁻` is the positive generator of the purely imaginary periods.

**`Level11.lean`.** The twisted central values of `11a1` in units of `Ω(E^D)`.

- `negOnePeriod_E11Q`: `Ω⁻(11a1) = 4π · Re w`, `w = ∫_{−1/3}^0 f₁₁`. This is read off Manin's lattice `2πi Λ_f`.
- `four_mul_L_twist_eta11`: for every `D` with `χ_D(11) = −1`, every twist model and every minimalising `C`,
  `4 |u_C| · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²`.
- `isGlobalMinimal_of_bezout`: `a Δ + b c₄ = q^k` for a prime `q`, together with `q¹² ∤ Δ`, gives global minimality.
- `isGlobalMinimal_twist_m3` and `isGlobalMinimal_twist_m67`: the twists `curve11a2.quadraticTwistOf 1 1` and
  `curve11a2.quadraticTwistOf 1 17` are globally minimal.
- `grossM11_m67`: `m₁₁(−67) = −6`.
- **`L_twist_eta11_neg_three`**: `L(f₁₁ ⊗ χ₋₃, 1) = Ω(E^{−3})`.
- **`L_twist_eta11_m67`**: `L(f₁₁ ⊗ χ₋₆₇, 1) = 9 · Ω(E^{−67})`.

**`Package.lean`.** The package of the five inputs.

- `GrossTwistInputs` has the five inputs of §2 as fields, each with its source in the doc comment.
- `GrossTwistInputs.L_twist_eq`: `L(f ⊗ χ_D, 1) = Ω(E^D) · κ_E t_D² λ(D)`.
- `shaQuotient E := #Ш(E) ∏ c_p / #E(ℚ)_tors²`.
- `bsdQuotient_eq_of_finrank_eq_zero`: at rank `0`, `bsdQuotient = Ω · shaQuotient`.
- `GrossTwistInputs.bsdQuotient_eq_iff`: at rank `0`, with `Ш` finite, `L(E^D, 1) = bsdQuotient(E^D)` holds exactly
  when `shaQuotient(E^D) = κ_E t_D² λ(D)`.
- `Level11.inputs11`: the package at `11a1` for every `D` and every minimalising `C`, with every field proved from the
  corpus:
  - Gross's formula: `gross_definite_formula_11`;
  - `⟨f, f⟩ = 5κ Re w`: `peterssonInnerCosets_eta11Form`;
  - `deg φ = 1`, `#tors = 5`;
  - `Ω = 10πκ = 5 L(f, 1)`: `Szpiro.realPeriod_E11Q`, `minimalRealPeriod_E11Q_eq_five_mul_Lf_one`;
  - `Ω⁻ = 4π Re w`;
  - the period relation.
- `kappa_inputs11`: `κ = 1/2`.
- `kappa_t_sq_lambda_inputs11_m67`: `κ t² λ = 9`.
- `Level11.bsdQuotient_m67_iff`: for `E^{−67}` of rank `0` with `Ш` finite, `L(f₁₁ ⊗ χ₋₆₇, 1) = bsdQuotient(E^{−67})`
  holds exactly when `#Ш · ∏ c_p / #tors² = 9`.

**`Siegel.lean`.** The connection to `GrossZagier/SiegelMetaplecticBSD`.

- `GrossTwistInputs.matchesTateBSD_iff_shaQuotient`: let `d` be a `SiegelMetaplecticBSDDatum` for `E^D` with
  `r_aut = 0` and leading value `L(f ⊗ χ_D, 1)`. Then `d.MatchesTateBSD` holds exactly when `rank E^D(ℚ) = 0`, `Ш` is
  finite and `#Ш · ∏ c_p / #tors² = κ_E t_D² λ(D)`.
- `Level11.matchesTateBSD_m67_iff`: the same at `11a1 ⊗ χ₋₆₇`, with right-hand side `9`.

**Named inputs.** No Lean statement on this lane takes a hypothesis beyond those displayed in its signature.

- **The package fields.** The five fields of `GrossTwistInputs` are equations between numbers, and each has its source:
  - Gross (1987), Prop. 11.2;
  - Zagier (1985) with Manin constant `1`;
  - Mestre (1986);
  - Birch–Swinnerton-Dyer for `E`;
  - the period relation, which is proved here.

  At `11a1` all five are discharged by corpus theorems (`inputs11`).
- **The minimal model of the twist.** This is a hypothesis, `IsGlobalMinimal ℤ (C • E^D)`, in the general-`D`
  theorems. It is discharged at `D = −3` and `D = −67`.
- **The datum of `E^D`.** In `Siegel.lean` this is a hypothesis: a `SiegelMetaplecticBSDDatum` of `E^D` with
  `r_aut = 0` and `Q_aut = L(f ⊗ χ_D, 1)`. Its modularity field is coefficientwise modularity of the twist, a classical
  consequence of the modularity of `E` (`a_n(E^D) = χ_D(n) a_n(E)` for `(n, D) = 1`), which the corpus does not yet
  have for twists.

## 7. Which instance of the conjecture each identity is

`SiegelMetaplecticTateEquivalenceConjecture` asks, for every `E/ℚ`, for a datum `d` with `d.MatchesTateBSD`. At the
curve `E^D`, with the datum of its newform `f ⊗ χ_D` (rank `0`), `matchesTateBSD_iff_shaQuotient` shows that this
instance is exactly the conjunction of three statements:

- `rank E^D(ℚ) = 0`;
- `Ш(E^D)` is finite;
- `#Ш(E^D) ∏ c_p / #tors² = κ_E t_D² λ(D)`.

So each of the 2949 nonvanishing rows of the table is the leading-coefficient clause of one instance of the conjecture,
at one curve `E^D`, with the automorphic side written as a lattice amplitude. Each of the 554 vanishing rows is an
instance of the rank clause at `r_aut = 2`. Those are outside the rank-zero packages, and the corpus witnesses them only
through `TowerChannelWitness` at `r ≥ 2`.

## 8. Open items

- **General-`D` period relation for minimal models.** At `11a1` this needs the global minimality of the twist model for
  every `D`; the Lean statement takes it as a hypothesis. For odd squarefree `D` prime to `2 · 31`, the model
  `curve11a2.quadraticTwistOf 1 ((1 − D)/4)` has `gcd(Δ, c₄) = D²` and `v_p(Δ) = 6` at `p | D`. A version of
  `isGlobalMinimal_of_bezout` for composite `D` would discharge it for all such `D`.
- **The `2`-adic rule for `u_D`** (`u_D = 2` exactly when `8 | D` and `a₂(E)` is even). It is asserted numerically, not
  proved. It concerns the minimal model at `2` of the twist by a discriminant divisible by `8`.
- **The levels other than `11`.** The ratio tables are proved. The package needs `⟨f, f⟩`, `Ω` and `Ω⁻` at those
  levels; the corpus has the real periods (`GenusOneBSD.CentralValuePeriod`, `Level{67,73,89,109,113}` bridges) but not
  Petersson norms in terms of periods.
- **Coefficientwise modularity of `E^D`.** This would let the datum hypothesis of `Siegel.lean` be built from
  `twistChiD`.
- **The split side in Lean.** No corpus statement yet links the Heegner index to `Ш(E^D)` beyond 37b1's rank-one
  package.

## 9. Split-side results `[script]`

At `|D| ≤ 300` there are 181 split twists: 46 at `11a1`, 45 at `17a1`, 45 at `19a1` and 45 at `37b1`.

- 180 of them have analytic rank `1`. At every one, `#Ш_an(E^D) = 1` and PARI's Heegner point generates
  `E^D(ℚ)/tors` (`n_D = 1`).
- The other one, `37b1 ⊗ χ₋₁₃₉`, has analytic rank `3`.

So in this range the split side carries no `Ш`: the index `n_D` is `1` throughout, and the nontrivial squares of §3 all
come from the inert side. A run at `|D| ≤ 600` was stopped after 35 minutes. The cost there is the analytic rank of
twists of conductor up to `37 · 600²`.

## References

- B. Birch, *Elliptic curves over ℚ: a progress report*, Proc. Sympos. Pure Math. 20 (1971).
- J. W. S. Cassels, *Arithmetic on curves of genus 1. IV. Proof of the Hauptvermutung*, J. reine angew. Math. 211
  (1962).
- B. Edixhoven, *On the Manin constants of modular elliptic curves*, Progr. Math. 89 (1991).
- B. Gross, *Heights and the special values of L-series*, CMS Conf. Proc. 7 (1987).
- B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986).
- W. Kohnen and D. Zagier, *Values of L-series of modular forms at the center of the critical strip*, Invent. Math. 64
  (1981).
- Yu. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR 36 (1972).
- J.-F. Mestre, *La méthode des graphes. Exemples et applications*, Proc. Int. Conf. Class Numbers and Fundamental Units
  (Katata, 1986).
- J. Tate, *On the conjectures of Birch and Swinnerton-Dyer and a geometric analog*, Sém. Bourbaki 306 (1966).
- J.-L. Waldspurger, *Sur les coefficients de Fourier des formes modulaires de poids demi-entier*, J. Math. Pures Appl.
  60 (1981).
- D. Zagier, *Modular parametrizations of elliptic curves*, Canad. Math. Bull. 28 (1985).
