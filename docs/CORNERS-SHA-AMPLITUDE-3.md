# Ш as a squared lattice amplitude, round three

Rounds one and two (STRUCTURES 1.340, 1.343; `docs/CORNERS-SHA-AMPLITUDE.md`,
`docs/CORNERS-SHA-AMPLITUDE-2.md`) proved, at `11a1`, the package

  `BSD(E^D) ∧ Ш finite ⟺ rank E^D(ℚ) = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = κ_E t_D² λ(D)`

for every odd negative fundamental `D` with `χ_D(11) = −1`, from five inputs (`GrossTwistInputs`):
Gross's formula, the Petersson identity `8π² ⟨f, f⟩ = deg φ · Ω Ω⁻`, Mestre's
`⟨ψ, ψ⟩ = deg φ · #tors`, `L(E, 1) = Ω · L(E, 1)/Ω`, and the period relation for the twist.
Round three takes it to levels 17 and 19 and to even `D` at 11. All modules are in
`tau-track/TauTrack/Corners/ShaAmplitude/`.

## 1. The lattice comparison at 17 and 19 (`Lattice17`, `CentralBound`, `Petersson1719`)

Gross's formula at 17 and 19 is in the corpus (`GrossPrime.Q17.gross_formula_17`,
`GrossPrime.Q19.gross_formula_19`, given Prop. 6.4 for the Gross point; unconditional at the
listed `D` in `Q17GrossSmall`, `Q17GrossPrimeD`, `Q19GrossSmall`, `Q19GrossPrimeD`). The input that
was missing is the Petersson identity in terms of the curve's periods. It is now proved with no
hypothesis:

* `petersson17 : 8π² ⟨f₁₇, f₁₇⟩ = 1 · Ω(17a1) · Ω⁻(17a1)`,
* `petersson19 : 8π² ⟨f₁₉, f₁₉⟩ = 1 · Ω(19a1) · Ω⁻(19a1)`,

with `Ω⁻ = negOnePeriod (E_ℝ)`, the real period of the twist by `−1`. This is Zagier's identity
(1985) with `deg φ = 1` and Manin constant `1` in the imaginary direction.

**The argument.** Let `B` be a period bridge (`PeriodBridge.bridge17`, `bridge19`: `X₀(N)` of genus
one), and `Δ(W) < 0`.

1. `negOnePeriod_spec`: the purely imaginary periods of `W_ℂ` are `ℤ · iΩ⁻` (the lattice of the
   twist by `−1` is `i Λ_W`, and its real points are cyclic).
2. `I_mul_sqrt_mul_L_twist_mem`: `i√|D| · L(f ⊗ χ_D, 1) ∈ Λ_W` for every negative fundamental `D`
   prime to `N`. The Birch–Manin formula (`Heegner.BirchManin`) with the Gauss sum `i√|D|`
   (`ShimuraKohnen.gaussSum_chiD`) writes the value as `2πi Σ_a χ_D(a) ∫₀^{a/|D|} f`; each integral
   is a period of `f` (`Manin.LevelN.cuspIntegral_zero_div_mem`), and `2πi Λ_f ⊆ Λ_W`
   (`PeriodBridge.period_mem_periodLattice`).
3. `exists_int_sqrt_mul_L_twist_eq`: so `√|D| · L(f ⊗ χ_D, 1) = k Ω⁻` with `k ∈ ℤ`.
4. At one discriminant (`D₀ = −3` at 17, `D₀ = −4` at 19) Gross's formula with
   `L(f, 1) = Ω/4`, resp. `Ω/3`, makes the value positive, so `k ≥ 1`, and turns `k = 1` into the
   Petersson identity (`petersson17_of_lt`, `petersson19_of_lt`).
5. `k < 2` is one inequality, `√|D₀| · L(f ⊗ χ_{D₀}, 1) < 2Ω⁻` (numerically the ratio is `1/2`).

**The inequality (`CentralBound`, `Petersson1719`).**

* Upper bound for the twisted central value. `L_one_le_of_series`: for a form with root number
  `+1`, real coefficients `|c_m| ≤ m²` and `L(F, 1) = 2 Σ c_m e^{−2πm/√N'}/m` (TauCeti's functional
  equation through `Kk 0 y = e^{−y}/y`, `Kk_zero_eq`), the partial sum to `M` plus a geometric tail
  bound (`tail_Kk_zero_le`) bounds `L(F, 1)` from above. At 17 the twist has level `153`, root
  number `+1` (`hasRootNumber_twist17_m3`), and the first 20 coefficients
  `χ₋₃(m) a_m(17a1)` are checked against the curve's `a_m` (`chi_an17`); at 19 the twist has level
  `304`, 30 coefficients (`chi_an19`). Exponentials are bounded by rational enclosures
  (`exp_neg_half_le`, `exp_neg_quarter_le`, and their analogues at 19).
* Lower bound for `Ω⁻`. `realPeriod_ge_of_pieces`: `Ω(W) = ∫ dx/√Ψ₂` over the real component,
  split at a point `b`: on `(r, b)` with `Ψ₂ ≤ M` the piece is at least `2(b − r)/√M`; beyond `b`
  with `Ψ₂ ≤ C(x − s)³` it is at least `4/√(C(b − s))` (`lintegral_Ioi_inv_sqrt_cube_sub`). At 17
  the twist by `−1` has `Ψ₂ = 4x³ + 3x² − 2x + 55` (`Ψ₂Sq_negOne17`); at 19,
  `4x³ − 4x² − 36x + 59` (`Ψ₂Sq_negOne19`). A cubic bound alone gives about a third of `Ω⁻` at 19,
  which is why the two-piece lemma was needed.
* Values: `√3 L(f₁₇ ⊗ χ₋₃, 1) = Ω⁻(17a1) = 2.745739…`; `2 L(f₁₉ ⊗ χ₋₄, 1) = Ω⁻(19a1) = 4.127092…`.
  The certified bounds leave room: the upper bound on the value and the lower bound on `Ω⁻` are
  each within a few per cent (`hlt17`, `hlt19`).

Headline: `sqrt_mul_L_twist17_m3 : √3 · L(f₁₇ ⊗ χ₋₃, 1) = Ω⁻(17a1)`,
`sqrt_mul_L_twist19_m4 : 2 · L(f₁₉ ⊗ χ₋₄, 1) = Ω⁻(19a1)`, `petersson17`, `petersson19`.

**37b: not attempted.** At `37b1` the discriminant is positive (`Δ = 37³ > 0`), so the imaginary
periods are not `ℤ · iΩ⁻` but an index-two sublattice question, and `deg φ = 2`. Step 1 and
step 4 need a different form there. The round-two description stands: the package at 37b reduces
to the ratio `2π Ω_b / Ω⁻(37b1)`.

## 2. The package at 17 and 19 (`Package1719`)

`inputs17`, `inputs19`: the five inputs, with Gross's Prop. 6.4 for `c_D` as the only hypothesis.

| input | 17a1 | 19a1 |
|-------|------|------|
| Gross's formula | `gross_formula_17`, `P = ⟨ψ, ψ⟩ = 4` | `gross_formula_19`, `P = 3` |
| Petersson | `petersson17` | `petersson19` |
| Mestre | `4 = 1 · 4` | `3 = 1 · 3` |
| `L(E, 1)` | `Ω/4` (`L_cusp17_one_eq_period_div_four`) | `Ω/3` |
| period relation | TauCeti's `sqrt_mul_minimalRealPeriod_quadraticTwistOf` | same |

So `κ_E = 1/(2 · 4 · 1/4) = 1/2`, resp. `1/(2 · 3 · 1/3) = 1/2`, and `λ(D) = 1/2` (the twist
model is globally minimal, `isGlobalMinimal_twist17`, `isGlobalMinimal_twist19`, from round two's
`isGlobalMinimal_quadraticTwistOf` with `Δ(17a1) = −17⁴`, `Δ(19a1) = −19³`).

The datum side is round two's argument: `LFunction_twist17`, `LFunction_twist19` (two kernel
checks over `𝔽₂` each) and `hcoeff_twist17`, `hcoeff_twist19` from `modularity17`,
`modularity19`.

* `birchSwinnertonDyer_twist17_iff`: for every odd negative fundamental `D` with `χ_D(17) = −1`,
  Prop. 6.4 for `c_D`, `t_D ≠ 0`, and every `t, n ∈ ℤ` with `t² − 4n = D`,

  `BSD(E^D) ∧ Ш finite ⟺ rank E^D(ℚ) = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = t_D²/4`,

  `t_D = Σ_i ψ_i e_i(D)` (`amp17`).
* `birchSwinnertonDyer_twist19_iff`: the same at 19.
* Instances, with Prop. 6.4 a kernel check from the corpus:

| level | `D` | `(t, n)` | `e(D)` | right side | `#Ш_an`, `∏ c_p`, `#tors` (table) |
|-------|-----|----------|--------|------------|-----------------------------|
| 17 | `−3` | `(1, 1)` | `(2, 0)` | 1 | 1, 4, 2 |
| 17 | `−7` | `(1, 2)` | `(0, 2)` | 1 | 1, 4, 2 |
| 17 | `−11` | `(1, 3)` | `(0, 2)` | 1 | 1, 4, 2 |
| 17 | `−23` | `(1, 6)` | `(6, 4)` | 1 | 1, 4, 2 |
| 17 | `−31` | `(1, 8)` | `(6, 4)` | 1 | 1, 4, 2 |
| 17 | `−71` | `(1, 18)` | `(12, 10)` | 1 | 1, 4, 2 |
| 17 | `−79` | `(1, 20)` | `(6, 8)` | 1 | 1, 4, 2 |
| 17 | `−107` | `(1, 27)` | `(6, 4)` | 1 | 1, 4, 2 |
| 17 | `−131` | `(1, 33)` | `(6, 8)` | 1 | 1, 4, 2 |
| 17 | `−643` | `(1, 161)` | `(18, 0)` | **81** | **81**, 4, 2 |
| 19 | `−7` | `(1, 2)` | `(0, 2)` | 1 | 1, 1, 1 |
| 19 | `−11` | `(1, 3)` | `(0, 2)` | 1 | 1, 1, 1 |
| 19 | `−43` | `(1, 11)` | `(0, 2)` | 1 | 1, 1, 1 |
| 19 | `−47` | `(1, 12)` | `(8, 6)` | 1 | 1, 1, 1 |
| 19 | `−131` | `(1, 33)` | `(8, 6)` | 1 | 1, 1, 1 |

(`birchSwinnertonDyer_17_m3_iff`, …, `birchSwinnertonDyer_19_m131_iff`.) The last column is
round one's table `scripts/numerics/corners/sha_amplitude/sha_amplitude_table.tsv` (exact
twisted modular symbols); at 17 the Tamagawa numbers are `c₁₇ = c_{|D|} = 2`. It is a check, not
part of the proofs. At 19 and `D = −23`, `−83` the amplitude is `0` (`e = (4, 4)`); the table gives
analytic rank `2`, and the rank-zero statement does not apply.

## 3. The corner at 17

`corner_amplitude` (round two) is level-agnostic. At 17 the classes are the two maximal orders of
the quaternion algebra ramified at `17, ∞`, with weights `w = (3, 1)` and `ψ = (1, −1)`; the class
`O₀` has unit group of order `6`. `amp17_mul_of_corner`: if `e₁(D) = 0` and Eichler's relation
`u(e₀/6 + e₁/2) = h(D)` holds, then `t_D · u = 6 h(D)`. Hence `birchSwinnertonDyer_corner17_iff`:

  `BSD(E^D) ∧ Ш finite ⟺ rank = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = (3h(D)/u)²`.

**The instance (`Gross17m643`, `birchSwinnertonDyer_m643_iff`).** `D = −643` is prime,
`χ₋₆₄₃(17) = −1`, `e(−643) = (18, 0)` (a kernel count on Gross's ternary lattices), Prop. 6.4 for
`c₋₆₄₃` is a kernel check (`prop64_17_m643`), `h(−643) = 3` (`primitiveReducedForms_643`: the
reduced forms are `[1, 1, 161]`, `[7, ±1, 23]`; a reduced form has `3a² ≤ 643` and
`c = (b² + 643)/(4a)`, so the kernel checks `14 · 29` pairs `(a, b)` rather than TauCeti's full
box, which exceeds the memory cap at this size), `u = 1`, and Eichler's relation `18/6 + 0 = 3` is
checked, not assumed. So

  **`BSD(17a1 ⊗ χ₋₆₄₃) ∧ Ш finite ⟺ rank = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = (3 · 3)² = 81`.**

The table: `#Ш(17a1 ⊗ χ₋₆₄₃)_an = 81`, `c₁₇ = c₆₄₃ = 2`, `#tors = 2`. The `(18, 0)` row also carries
Gross's formula at `−643` unconditionally (`gross_formula_17_m643`, value `18²/4`), and
`central_values_ne_zero_17_m643`.

## 4. Even `D` at 11 (`TwistEven11`)

Round two left the even-`D` BSD equivalence open because `LFunction_twist_odd` used the trace
relation at `2`. `LFunction_twist_of_two` replaces it: when `2 ∣ D` the twist is additive at `2`,
`a_{2^e}(E^D) = 0 = χ_D(2^e) a_{2^e}(E)` for `e ≥ 1`, and the Euler factor at `2` is `1`.
`LFunction_W8_two_pow_succ` and `LFunction_W4_two_pow_succ` check this on the minimal models
`W₈(k)` (`8 ∣ D`) and `W₄(m)` (`D = 4m`, `m ≡ 3 mod 4`) of round two. Results:

* `birchSwinnertonDyer_twist11_eight_iff` (`8 ∣ D`, right side `m₁₁(D)²/8`) and
  `birchSwinnertonDyer_twist11_four_iff` (`D = 4m`, right side `m₁₁(D)²/4`), and the
  `MatchesTateBSD` versions;
* instances `birchSwinnertonDyer_m56_iff` (right side `2`) and `birchSwinnertonDyer_m20_iff`
  (right side `1`).

So at `11a1` the equivalence now holds for every negative fundamental `D` with `χ_D(11) = −1` and
`m₁₁(D) ≠ 0`.

## 5. The tower witness at level `11 D²`: not reached

`TwistDatum.twistDatum11` takes the tower witness `w : RankZeroSiegelMetaplecticBSD (11 D²) …` as
an argument. The structure (`GrossZagier.SiegelMetaplecticBSD`) asks for an all-genera Yoshida
lift of the form, its genus-two Fourier coefficients, a Brandt constant, and Böcherer's identity
`√|D'| L(g, 1) L(g ⊗ χ_{D'}, 1) = c π² ⟨g, g⟩ a(T_{D'})²` over an admissible family of `D'`. For
`g = f₁₁ ⊗ χ_D` at level `11 D²`, `L(g ⊗ χ_{D'}, 1) = L(f₁₁ ⊗ χ_{DD'}, 1)` with `DD' > 0`, a real
quadratic twist, outside Gross's definite setting. The corpus constructs the structure at levels
11 and 37 only (`siegelMetaplecticBSD_11a1`, `siegelMetaplecticBSD_37b1`; listed 17 Dec 2026 with
`grep -rn "RankZeroSiegelMetaplecticBSD" TauTrack`). What is missing: a definite quaternion
order whose Brandt module carries `f₁₁ ⊗ χ_D` (for instance an Eichler order of level `D²` in the
algebra ramified at `11, ∞`; not a maximal order, so none of the corpus's `TernarySplit` data
applies), its genus-two theta series, and Böcherer's identity for it. `MatchesTateBSD` does not read the witness, so the
statements of §§2–4 do not need it.

## Named hypotheses

One, in the general-`D` statements at 17 and 19: `hP : GrossProp64 N lat hD (grossPoint w (emb D))`,
Gross's Proposition 6.4 (B. Gross, *Heights and the special values of L-series*, CMS Conf. Proc. 7,
1987): the height form of the Gross point `c_D` is the trace of `Θ_K · V_N Θ_K`. It is a true
classical statement about `c_D`, and it does not contain the conclusion (it says nothing about
`E^D`, `Ш` or `L(E^D, s)`). At every listed `D` it is discharged by a kernel computation. Eichler's
relation in `birchSwinnertonDyer_corner17_iff` is an explicit equation, checked at `−643`.

## Builds

Each module built alone under `MemoryMax=6G` (`LEAN_NUM_THREADS=2`), after deleting its build
artifacts; scope `memory.peak`: `TwistEven11` 1.06 GB, `Lattice17` 1.03 GB, `Gross17m643` 3.86 GB
(the ternary counts at `−643`), `CentralBound` 1.06 GB, `Petersson1719` 1.16 GB, `Package1719`
1.08 GB. The kernel search of TauCeti's whole reduced-form box at `−643` exceeded 4 GB and was
replaced by the `(a, b)` table above. `#print axioms` on the headline theorems:
`propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom` or `native_decide`;
`decide +kernel` for the traces over `𝔽₂`, the coefficient lists, the embedding counts at `−643`,
and the `(a, b)` table for `h(−643)`.
