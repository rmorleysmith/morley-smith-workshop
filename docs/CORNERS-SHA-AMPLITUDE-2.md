# Ш as a squared lattice amplitude, round two

Round one (STRUCTURES 1.340, `docs/CORNERS-SHA-AMPLITUDE.md`) proved, at `11a1`,

  `4 · |u_D| · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²`

for every inert `D` and every minimalising change of variables, and the package
`bsdQuotient(E^D) = L(f ⊗ χ_D, 1) ⟺ #Ш · ∏ c_p / #tors² = κ_E t_D² λ(D)` from five inputs. Two
things were left as hypotheses: the global minimality of the twist model, and the identification
of `L(E^D, s)` with `L(f ⊗ χ_D, s)` (the `SiegelMetaplecticBSDDatum` fields). Round two removes
both at `11a1` for every odd `D`, proves the 2-adic rule `|u_D| = 2 ⟺ 8 ∣ D`, and proves the
corner factor. All modules are in `tau-track/TauTrack/Corners/ShaAmplitude/`.

## 1. The datum side, unconditional (`TwistOdd`, `EveryD11`, `TwistDatum`)

**Twisted modularity for composite `D`.** `RankTwoTwist.Rule.LFunction_twist` covers `D = −q`,
`q ≡ 3 (mod 4)` prime. `LFunction_twist_odd` runs the same argument for every odd fundamental `D`
(squarefree, `D ≡ 1 mod 4`) prime to the conductor `N` of `E₀`: the trace relation
`a_p(E^D) = χ_D(p) a_p(E₀)` at odd `p` is TauCeti's `frobeniusTrace_quadraticTwistOf` with
`fundamentalDiscriminantChar_natCast_eq_legendreSym`; at `p = 2` the reduction of
`E₀.quadraticTwistOf t n` is the twist by `x² + x + n`, and `χ_D(2) = (−1)ⁿ` because
`D ≡ 1 − 4n (mod 8)`, so the relation is two finite checks (`frobeniusTrace_two_twist`); the
twist is additive at every `p ∣ D` (`v_p(Δ) = 6`). At `11a1` the two checks are kernel decisions
and `hcoeff_twist11` gives `aₙ(E^D) = χ_D(n) aₙ(f₁₁)` for every odd fundamental `D` with
`11 ∤ D`, from the corpus's `Szpiro.EichlerShimura.modularity_E11Q`.

**Tate's side.** `AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff`: for a curve whose
coefficients are those of `f ⊗ χ_D` with `L(f ⊗ χ_D, 1) ≠ 0`, TauCeti's `BirchSwinnertonDyer`
together with finiteness of `Ш` holds exactly when `rank = 0`, `Ш` is finite and
`bsdQuotient = L(f ⊗ χ_D, 1)`. Combined with the package:

* `birchSwinnertonDyer_twist11_iff`: for every odd negative fundamental `D` with
  `χ_D(11) = −1`, `m₁₁(D) ≠ 0`, and every `t, n` with `t² − 4n = D`,

  `BSD(E^D) ∧ Ш(E^D) finite ⟺ rank E^D(ℚ) = 0 ∧ Ш(E^D) finite ∧ #Ш · ∏ c_p / #tors² = m₁₁(D)²/4`.

* `matchesTateBSD_twist11_iff`: the same right side for `d.MatchesTateBSD`, for **every**
  `SiegelMetaplecticBSDDatum d` of `E^D`, with no hypothesis on `d` (through the corpus's
  `matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha`).
* Instances: `birchSwinnertonDyer_m67_iff` (right side `9`), `birchSwinnertonDyer_m3_iff`
  (`1`), `matchesTateBSD_m67_iff'`, `matchesTateBSD_m3_iff`. These replace round one's
  `matchesTateBSD_m67_iff`, which assumed `r_aut = 0` and `Q_aut = L(f ⊗ χ₋₆₇, 1)`.

**The datum built from `twistChiD`.** `twistChiD N hD f` lives on `Γ₁(N D²)`; the datum needs a
`Γ₀` form. `twistChiD_mem_cuspFormCharSpace_one` (from TauCeti's
`CuspForm.twist_mem_cuspFormCharSpace` and `χ_D² = 1` on units) puts it in the
trivial-nebentypus space, and `twistChiD0 := cuspFormCharSpaceOneEquiv …` is the same function as
a cusp form on `Γ₀(N D²)`. `twistDatum11` is the `SiegelMetaplecticBSDDatum` of `11a1 ⊗ χ_D` with
`f = twistChiD0`, `r_aut = 0`, `Q_aut = Ω(E^D) m₁₁(D)²/4`: modularity, order of vanishing and
leading coefficient are proved; the tower witness is an argument
`w : RankZeroSiegelMetaplecticBSD (11 D²) (twistChiD0 …)`.

*Where it stops.* The tower witness is a genus-two lift of `f₁₁ ⊗ χ_D` at level `11 D²` with
Böcherer's identity for the twists `L(f₁₁ ⊗ χ_D ⊗ χ_{D'}, 1) = L(f₁₁ ⊗ χ_{DD'}, 1)`, `DD' > 0`
(real quadratic twists). The corpus constructs such packages at levels 11, 32 and 37 only.
`MatchesTateBSD` does not read the witness, so the statements above do not need it.

## 2. Every `D` at 11 (`Minimal`, `TwoAdic11`, `TwoAdicIff11`)

**Minimality without Bézout.** `isGlobalMinimal_of_forall_not_pow_twelve_dvd`: an integral
equation with `p¹² ∤ Δ` at every prime is globally minimal (every height-one prime of `ℤ` is
principal). For the twist model, `Δ = D⁶ Δ_E` (TauCeti's `Δ_quadraticTwistOf`), so
`isGlobalMinimal_quadraticTwistOf` needs only `p² ∤ D` and `p⁶ ∤ Δ_E`. At `11a1`
(`Δ = −11⁵`) every odd squarefree twist model is globally minimal (`isGlobalMinimal_twist11`),
and `four_mul_L_twist_eta11_odd`: `4 · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²` for every odd inert
`D`, with no minimality hypothesis. The Bézout certificates of round one are not needed.

**`8 ∣ D`.** For `D = 8k`, the model `E.quadraticTwistOf 0 (−2k)` scaled by `u = 2` is the
integral equation `W₈(k) : y² = x³ − 2k x² − 40k² x − 158k³`, `Δ = −2⁶ · 11⁵ · k⁶`, globally
minimal (`isGlobalMinimal_twist11_eight`). Hence `eight_mul_L_twist_eta11_eight`:
`8 · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²`, the package `bsdQuotient_twist11_eight_iff` (right side
`m₁₁(D)²/8`), and the instance `D = −56` (`m₁₁(−56) = −4`, right side `2`; PARI: `#Ш = 1`,
`c₇ = 2`).

**`D = 4m`, `m ≡ 3 (mod 4)`.** The model `W₄(m) : y² = x³ − 4m x² − 160m² x − 1264m³` has
`v₂(Δ) = 12` and is still minimal at 2 (`isMinimal_W4_two`). The proof uses TauCeti's Step 11 of
Tate's algorithm (`isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆`): a change of
variables over `ℤ_(2)` with `2ⁱ ∣ aᵢ` would need `4 ∣ t` (from `a₃`), `2 ∣ r` (from `a₆` mod 2),
`2 ∣ s` and `4 ∣ r` (from `a₂`), and then `2⁶ ∣ a₆` reads `(t/4)² ≡ m³ ≡ 3 (mod 4)`
(`two_adic_obstruction`, valid in any domain where 2 is prime). So `|u_D| = 1`:
`four_mul_L_twist_eta11_four`, `bsdQuotient_twist11_four_iff` (right side `m₁₁(D)²/4`), instance
`D = −20` (`m₁₁(−20) = −2`, `L(f₁₁ ⊗ χ₋₂₀, 1) = Ω(E^{−20})`; PARI: `#Ш = 1`, all `c_p = 1`).

**The rule.** `abs_u_eq_of_isGlobalMinimal`: two minimalising changes of variables of one curve
have the same `|u|` (TauCeti's `abs_Δ_reducedMinimalModel_eq_iff` and
`reducedMinimalModel_smul`). With the three cases above, `abs_u_twist11_eq_two_iff`: for every
fundamental `D`, any `t ∈ {0, 1}`, `n` with `t² − 4n = D`, and any `C` making
`E.quadraticTwistOf t n` globally minimal,

  `|u(C)| = 2 ⟺ 8 ∣ D`,

and `|u(C)| = 1` otherwise. No condition on the sign of `D` or on `χ_D(11)` is needed.

For even `D` the twist is additive at 2 and `LFunction_twist_odd` does not apply, so the even-`D`
statements are the value identity and the package, not the BSD equivalence of §1. The trace
relation at `p = 2` would have to be replaced by the vanishing `a₂(E^D) = 0 = χ_D(2) a₂(E)`, and
the Euler factor at 2 by the additive one, inside `LFunction_twist_odd`'s argument; this was not
done.

## 3. Beyond 11: not reached

The package `GrossTwistInputs` needs, at a level `N`, Gross's formula (`gross`) and
`8π² ⟨f, f⟩ = deg · Ω(E) · Ω⁻(E)` in terms of the **curve's** periods (`petersson`), together
with TauCeti's `√|D| Ω(E^D) = |u_D| Ω⁻(E)` (`period`).

* **17 and 19.** The corpus proves Gross's formula only at 11 and 37b
  (`GrossDefiniteFormula.gross_definite_formula_11`, `gross_definite_formula_37b`; listed
  17 Dec 2026 with `grep "theorem gross_definite_formula"` over `TauTrack/`). At 17 and 19 it has
  theta series and Brandt matrices (`BSDLadder.Theta17`, `BSDLadder.Theta19`,
  `TernarySplit.Q17Eigen`, `TernarySplit.Q19Brandt`) but no central-value formula. So the
  `gross` input itself is missing, as well as the period comparison.
  `Manin.peterssonInnerCosets_eq` expresses `⟨f, f⟩` through the modular symbols of `f`, and
  `PeriodBridge.period_mem_periodLattice` gives only `2πi Λ_f ⊆ Λ_W`.
* **37b.** Gross's formula and the twisted values are there:
  `Linkups.GrossPeriods.sqrt_mul_L_twist_cusp37b`, `√|D| · L(f_b ⊗ χ_D, 1) = 2π Ω_b m(D)²` with
  `Ω_b = Gross37Twists.omegaB` (a combination `Y₇ − Y₂/2` of periods of `f_b`); and
  `peterssonInner_cusp37b_eq`. With `period`, the package at 37b reduces to one number, the ratio
  `2π Ω_b / Ω⁻(37b1)`. The corpus fixes the **real** period against the form
  (`Bridge37b.minimalRealPeriod_E37bQ_eq`, `L_cusp37b_one_eq_period_div_three`), but not
  `Ω⁻`. `Bridge37b.period_mem_periodLattice37b` gives only `2πi Λ_f ⊆ Λ_W`, which leaves the
  index of `2πi Λ_f` in `Λ_W` undetermined, and with it the ratio. Fixing it needs either the
  reverse inclusion (as at 11, `Szpiro.X0ElevenParametrization.periodLattice_E11C_eq_Lf` through the
  `g₂, g₃` identities of `Szpiro.FaltingsIsogeny11`) or certified enclosures of `Ω⁻(37b1)` and
  `Ω_b`. Neither is in the corpus: the only lattice equalities are at 11 (listed with
  `grep -E "theorem (periodLattice_eq|periodLattice_le|mem_periodLattice.*_iff)"` over
  `TauTrack/`, 17 Dec 2026). `GrossTwistInputs` at 37b is therefore not discharged.

## 4. The corner factor (`Corner`)

`corner_amplitude`: for any finite set of classes with weights `w_i`, embedding counts `e_i`,
eigenvector `ψ`, unit index `u = #O_D^×/2` and class number `h`, if the embeddings land in one
class `c` and Eichler's relation `Σ_i e_i u/(2w_i) = h` holds (Eichler 1955; Gross 1987, §1),
then `m · u = 2 ψ_c w_c h`, i.e. `s_D = m/2 = ψ_c w_c h / u`. At level 11 with the hexagonal class
as corner (`ψ₂ = −1`, `w₂ = 3`), `birchSwinnertonDyer_corner11_iff`:

  `BSD(E^D) ∧ Ш finite ⟺ rank = 0 ∧ Ш finite ∧ #Ш · ∏ c_p / #tors² = (3h(D)/u)²`.

The weight of the corner class enters as `w_c² = 9`. Instances, with `h(D)` the number of
primitive reduced forms (TauCeti's `primitiveReducedForms`) and the embedding counts evaluated in
the kernel (new boxes `tf_S1_bound427`, `tf_S2_bound427` for `|D| ≤ 427`), so Eichler's relation
is checked at each instance, not assumed:

| `D`    | `h` | `u` | `(e₁, e₂)` | right side | PARI `#Ш`, `∏ c_p` |
|--------|-----|-----|------------|------------|--------------------|
| `−3`   | 1   | 3   | (0, 2)     | 1          | 1, 1               |
| `−67`  | 1   | 1   | (0, 6)     | 9          | 9, 1               |
| `−235` | 2   | 1   | (0, 12)    | 36         | 9, 4               |
| `−427` | 2   | 1   | (0, 12)    | 36         | 9, 4               |

(`birchSwinnertonDyer_m235_iff`, `birchSwinnertonDyer_m427_iff`, `corner_m67`, `corner_m3`.)
At `−3` the corner weight `3` is cancelled by the three unit pairs of `ℤ[ρ]`.

## 5. The split side: not reached

The corpus's named Gross–Zagier statements are qualitative: `RankThree.GrossZagier` (torsion
Heegner trace ⇒ `(L(f)L(f ⊗ χ_D))′(1) = 0`) and `RankLadder.GrossZagierNonTorsion` (the converse
direction). A rank-one leading-coefficient clause `#Ш = [E(ℚ) : ℤP_D]²` needs the height formula
`L′(E^D, 1) = Ω · ĥ(P_D) · (…)`, which is not stated in the corpus. The numerical check of round
one stands (`heegner_split.py`: index² = `#Ш_an` at 180 rank-one twists, `|D| ≤ 300`).

## Named hypotheses

No new named hypothesis. Two arguments are explicit: Eichler's relation in `corner_amplitude` and
`birchSwinnertonDyer_corner11_iff` (an equation, verified by kernel computation at the four
instances), and the tower witness `w` of `twistDatum11`. Finiteness of `Ш` is a conjunct of the
statements, as in TauCeti's `BirchSwinnertonDyer`.

## Builds

Each module built alone under `MemoryMax=6G` (`LEAN_NUM_THREADS=2`). Clean rebuild, scope
`memory.peak`: `Minimal` 1.01 GB, `TwistOdd` 1.01 GB, `EveryD11` 1.01 GB, `Corner` 3.53 GB (the
ternary counts), `TwoAdic11` 1.03 GB, `TwoAdicIff11` 1.09 GB, `TwistDatum` 0.98 GB.
`#print axioms` on the headline theorems: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `axiom` or `native_decide`;
`decide +kernel` only for the traces of two curves over `𝔽₂`, the ternary counts and the class
numbers.
