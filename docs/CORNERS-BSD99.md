# The Birch–Swinnerton-Dyer formula for `E₉₉ = 11a3 ⊗ χ₋₃`, and rank zero at conductors 801 and 1017

Formalised 17 Dec 2026 on branch `lane/bsd99`. The Lean files are in
`tau-track/TauTrack/Corners/BSD99/` (namespace `TauTrack.Corners.BSD99`). The exact checks are in
`scripts/numerics/corners/bsd99/bsd99_invariants.py`.

**Status.**
- No `sorry`, `axiom` or `native_decide`. `decide` is used only on finite checks: over `ZMod 3`,
  `ZMod 4`, `ZMod 5`, `ZMod 7` and `ZMod 16`, and on small divisor sets and their cardinalities.
- Every theorem named in bold below prints `[propext, Classical.choice, Quot.sound]` under
  `#print axioms`.
- Each module builds in under ten seconds once its imports are built; peak resident memory of a
  module build is 5.6–6.2 GB (`/usr/bin/time -v` on a capped `lake build`).

**Result in one line.** For `E₉₉ : y² − 3y = x³ + 3x² − 9` every term of the rank-zero
Birch–Swinnerton-Dyer formula is computed in Lean except the odd part of `Ш`, and
`FormalConjectures.StrongBSD E₉₉` is proved equivalent to `Ш(E₉₉)[p] = 0` for all odd primes `p`.
Weak BSD is proved for the corner twists `89b1 ⊗ χ₋₃` (conductor 801) and `113a1 ⊗ χ₋₃`
(conductor 1017).

## Setting

- `E₉₉ = [0, 3, −3, 0, −9]` (`Twists.Twist99.curve99`), globally minimal; PARI's reduced minimal model
  is `[0, 0, 1, −3, −5]`, the minimal model of the twist of 11a3 by `χ₋₃`.
- Conductor `99 = 3²·11`; `Δ = −3⁶·11`; Kodaira type `I₀*` at 3 and `I₁` at 11.
- Already in the corpus before this lane: weak BSD (`Twists.WeakBSD99.weakBSD_E99`), rank 0 by a
  2-descent over the cubic field of `x³ + 3x² − 27/4` (`Twists.Descent99.finrank_point_E99`), and
  `L(E₉₉, s) = L(f₁₁ ⊗ χ₋₃, s)` (`Twists.Twist99.hcoeff_curve99`).

## Results by module

### `ShaTwo.lean`: `Ш(E₉₉)[2] = 0`
- `selmerGroup₂_model99_eq_bot`: **`Sel₂(E₉₉/ℚ) = 1`** for the model `y² = x³ + 3x² − 27/4`.
  - `Descent99` leaves one candidate class `[η]`, `η = 1 − θ`, `θ³ − 2θ² + 2 = 0`.
  - `unitEta_notMem_localCondition`: `[η]` fails the local condition at 2. Over any field with a
    valuation ring reducing onto `ℤ/4`, the equations `i = 0`, `ii = −6D²` (`D ≠ 0`) have no
    solution (`no_point_six_of_valuationSubring`); modulo 4 this is the system `ii = 2D²` of 11a3
    (`S52.even_of_point_mod_four`).
- `sha_torsionBy_two_E99`: **`Ш(E₉₉)[2] = 0`** for TauCeti's `Ш` on the integral model, through
  `S56.ShaTransfer` and `y ↦ y + 3/2`.
- Source: Cassels, *Lectures on Elliptic Curves*, §15; Cremona, *Algorithms for Modular Elliptic
  Curves*, §3.6.

### `Period.lean`: `Ω(E₉₉) = 4πa/√3`
Notation: `f = η(z)²η(11z)²`, `w = ∫_{−1/3}^0 f(z) dz`, `a = Re w > 0`.
- The lattice of 11a1 is `Λ₁ = 2πi(ℤ·5I₀ + ℤ·w)` (Manin constant 1, `Szpiro.modularParametrization11`).
  Its imaginary points are `ℤ·4πai`.
- `periodLattice_E3C_le`, `sub_conj_mem_E3C`: the lattice `Λ₃` of 11a3 lies in `Λ₁` and has the
  same imaginary points. This uses Vélu's 5-isogeny over `ℂ` (`Szpiro.FaltingsIsogeny`).
- `C99_smul`, `periodLattice_E99C`: `(u, r, s, t) = (i/√3, 0, 0, (u − 1)/2)` carries 11a3 to `E₉₉`
  over `ℂ`, so `Λ₉₉ = u·Λ₃`.
- `isGlobalMinimal_E99`: `v₃(Δ) = 6 < 12`, `v₁₁(Δ) = 1`.
- **`minimalRealPeriod_E99`: `Ω(E₉₉) = 4πa/√3`** (`omega99`).
- Source: Silverman, *The Arithmetic of Elliptic Curves*, VI.3 and X.2 (lattices of twists).

### `CentralValue.lean`: `L(E₉₉, 1) = Ω(E₉₉)` from the corner amplitude (route (b))
- `cornerAmplitude_rho`: `m₁₁(−3) = −2`, the coefficient of the Gross point of discriminant `−3`
  against the Brandt eigenvector `(1, −1)` (`GrossDefiniteFormula.grossM11_neg_three`).
- `sqrt_three_mul_L_twist_neg_three`: `√3 · L(f ⊗ χ₋₃, 1) = π a · m₁₁(−3)²`. This is the
  Birch–Manin form of Gross's formula at the corner, already in the corpus as
  `Linkups.GrossPeriods.sqrt_mul_L_twist_eta11`.
- **`bsdQuotient_eq_cornerAmplitude_sq`: `L(f ⊗ χ₋₃, 1)/Ω(E₉₉) = m₁₁(−3)²/4`.** The central value and
  the period are both written through the same Manin period `a`.
- **`L_twist_neg_three_one`: `L(f ⊗ χ₋₃, 1) = Ω(E₉₉)`.**
- **`continuation_one_eq_minimalRealPeriod`**: every continuation of `L(E₉₉, s)` to an open set
  containing 1 takes the value `Ω(E₉₉)` at 1 (identity theorem, `RankZero.continuation_eq_L`).
- Route (b) of the brief was used: the period inputs (`Szpiro.ManinLattice11`,
  `Manin.Level11TwistThree`, `Szpiro.FaltingsIsogeny11`) were all in the corpus.
- **Relation to STRUCTURES 1.251.** The identity `L/Ω = m₁₁(−3)²/4` is the rank-zero content, for
  `E₉₉`, of Conjecture 1.251 (`GrossZagier.SiegelMetaplecticTateEquivalenceConjecture`). The
  amplitude `m₁₁(−3)` is the corner coefficient of the Böcherer package of 11a1. A
  `SiegelMetaplecticBSDDatum E₉₉` would need `f ⊗ χ₋₃` as a form on `Γ₀(99)` and a Böcherer
  package at level 99; neither is constructed here.
- Sources: Gross, *Heights and the special values of L-series* (1987), Prop. 11.2 and Cor. 11.6;
  Birch (1971); Manin, *Parabolic points and zeta functions of modular curves* (1972).

### `Invariants.lean`: `∏ c_p = 1` and `E₉₉(ℚ)_tors = 0`
- **`tamagawaNumberAt_E99_primeThree`: `c₃ = 1`, type `I₀*`.**
  - The change `(1, 0, 0, 6)` gives `y² + 9y = x³ + 3x² − 27` (`C3_smul`). This is Step 6 of Tate's
    algorithm: `3 ∣ a₂`, `9 ∣ a₃`, `9 ∣ a₄`, `27 ∣ a₆`.
  - `isTateTerminal_C3`: the cubic `T³ + 3T² − 27` has discriminant `−3⁶·23`.
  - The residue cubic `T³ + T² − 1` has no root in `𝔽₃`, so `c₃ = 1 + 0`.
- **`tamagawaNumberAt_E99_primeEleven`: `c₁₁ = 1`, type `I₁`.** The change `(1, 9, 0, 7)` moves the
  node to the origin (`isTateTerminal_C11`).
- `tamagawaNumberAt_E99_of_notMem`: `c_v = 1` away from 3 and 11.
- **`tamagawaProduct_E99`: `∏_p c_p = 1`.**
- **`card_torsion_E99`: `#E₉₉(ℚ)_tors = 1`.** `#E₉₉(𝔽₅) = 7` and `#E₉₉(𝔽₇) = 10` are coprime
  (`card_point_curve99_zmod_five`, `_seven`; `GenusOneBSD.card_torsion_dvd_card_zmod`).
- New general lemmas:
  - `exists_intCast_dvd_sub`: every integer of `ℚ_v` is congruent to a rational integer modulo a
    uniformiser.
  - `tamagawaNumberAt_eq_one_of_Δ_notMem`: `c_v = 1` at primes of good reduction.
  - `tamagawaNumberAt_eq_tateLocalIndex_int`: the Tamagawa number of an integral model equals Tate's
    local index after an integral change of variables.
- Source: Tate, *Algorithm for determining the type of a singular fiber in an elliptic pencil*
  (1975).

### `StrongBSD.lean`: assembly
- **`birchSwinnertonDyer_E99_iff`**: TauCeti's `E₉₉.BirchSwinnertonDyer` holds if and only if
  `#Ш(E₉₉) = 1` whenever `Ш(E₉₉)` is finite.
  - Inputs: `GenusOneBSD.birchSwinnertonDyer_iff_of_rank_zero` with rank 0, torsion 1, `∏ c_p = 1`,
    a continuation on `ℂ`, and `L(E₉₉, 1) = Ω(E₉₉)/1`.
- **`strongBSD_E99_iff_sha_eq_bot`: `FormalConjectures.StrongBSD E₉₉ ↔ Ш(E₉₉) = 0`.**
- **`strongBSD_E99_iff_odd`: `FormalConjectures.StrongBSD E₉₉ ↔ ∀ p` odd prime, `Ш(E₉₉)[p] = 0`.**
  - `Ш` is torsion (`Unramified.isAddTorsion_H1`), so it vanishes once every `Ш[p]` does
    (`Index11.eq_bot_of_torsionBy_prime_eq_bot`); `Ш[2] = 0` is `ShaTwo`.
- No hypotheses are assumed. The remaining input, `Ш(E₉₉)[p] = 0` for odd `p`, is open in Lean; see
  below.

### `RankZeroTwists.lean`: rank 0 and weak BSD at conductors 801 and 1017
- **The curves.** `E₈₀₁ = [1, −4, 0, 36, −135]` and `E₁₀₁₇ = [1, 5, 0, 36, 189]`
  (`Twists.TwistRho`).
  - `C801_smul`: moving the 2-torsion point `(15/4, −15/8)` to the origin gives
    `E₈₀₁ ≅ E_{30, 801} : y² = x(x² + 30x + 801)`.
  - `C1017_smul`: likewise `(−21/4, 21/8)` gives `E₁₀₁₇ ≅ E_{−42, 1017}`.
  - In both cases `a² − 4b = −2304`.
- **The sharpened rank bound.**
  - `index_range_nsmul_mul_two_le`: if `f ∘ g = n` and some `x ∈ ker f` lies outside `g(B)`, then
    `2·[B : nB] ≤ [B : f(A)]·[A : g(B)]`.
  - `T0_notMem_range_twoIsogeny`: `T′ = (0, 0)` is not in `φ(E(ℚ))` when `b` and `a² − 4b` are not
    squares. Its preimages are 2-torsion, and the rational 2-torsion of `E_{a,b}` is `{O, (0,0)}`.
  - **`two_pow_finrank_mul_natCard_mul_two_le`: `2^r · #E(ℚ)[2] · 2 ≤ #S₁ · #S₂`.** This
    sharpens `CongruentDescent.two_pow_finrank_mul_natCard_le` by the factor 2 of `T′`. It is the
    rank formula `2^r = #α(E(ℚ))·#α′(E′(ℚ))/4` (Silverman–Tate, *Rational Points on Elliptic Curves*,
    III.6), read as an inequality through the Selmer bounds (Silverman, *AEC*, X.4.9).
- **Local obstructions with a middle term.** The corpus lemmas `CongruentDescent.quartic_padic_of_place`
  and `not_forall_quartic_of_padic` require a zero middle coefficient. The new lemmas allow one:
  - `exists_primitive_of_quartic₃`: primitive solutions of `N² = AM⁴ + BM²e² + Ce⁴`.
  - `not_exists_quartic₃_padic_of_dvd`: `p ∥ A, B, C` and the reduced quartic has only the trivial
    zero mod `p`.
  - `not_exists_quartic₃_padic_two_of_mod16`: the mod-16 test.
  - `quartic₃_padic_of_place`, `not_quarticSoluble_of_padic`: transport from the completion.
  - `not_quarticSoluble_three`, `not_quarticSoluble_two_of_scale` (variables `M`, `E = 2e`),
    `not_quarticSoluble_real_of_disc_neg`: the dispatchers.
- **The Selmer tables.**

  | curve | `S₁` (`d ∣ b`) | obstructed `d`, place | `S₂` (`d ∣ a² − 4b`) | obstructed `d`, place |
  |---|---|---|---|---|
  | `E_{30,801}` | `{1, 89}` | `3, 267` at 3; negatives at `∞` | `{1, −1}` | `±2` at 2; `±3, ±6` at 3 |
  | `E_{−42,1017}` | `{1, 113}` | `3, 339` at 3; negatives at `∞` | `{1, −1}` | `±2` at 2; `±3, ±6` at 3 |

  So `2^r · 2 · 2 ≤ 4`.
- **`finrank_point_E801`, `finrank_point_E1017`: `rank E(ℚ) = 0`.**
- **`weakBSD_E801`, `weakBSD_E1017`: `FormalConjectures.WeakBSD`** for both curves, via
  `TwistRho.weakBSD_E801_iff` and `TwistRho.weakBSD_E1017_iff` (1.332).

## What remains open for strong BSD of `E₉₉`: `Ш(E₉₉)[p] = 0` for odd `p`

The classical proof is Kolyvagin's theorem (*Euler systems*, 1990; Gross, *Kolyvagin's work on modular
elliptic curves*, 1991) for a Heegner point of `E₉₉` over an imaginary quadratic field in which 3 and
11 split, together with Gross–Zagier (1986) for its nontriviality. `K = ℚ(√−2)` qualifies:
`−2 ≡ 1 mod 3` and `−2 ≡ 3² mod 11`.

Numerically (printed only by the script):
- `E₉₉ ⊗ χ₋₈` has conductor 6336, root number −1 (both asserted), analytic rank 1, generator
  `(−1, 7)` on `[0, 0, 0, −12, 38]`, and `Ш_an = 1.000…`.
- So `#Ш_an(E₉₉/K) = 1`.
- The index `[E₉₉(K) : ℤy_K]` was not computed.

The corpus statement `LocalTamagawa.kolyvagin_over_rat_of_sign_neg_one_of_vanishing` has the right
shape (sign `−1` on `y_K`, conclusion about `Ш(E/ℚ)[p]`). Its inputs for `E₉₉` are missing:

1. **A Heegner system of level 99** (`Kolyvagin.RingClassHeegnerPoints … E₉₉ p … (−1) y_K`).
   - The corpus constructs one only at level 11 (`Heegner/Level11HeegnerSystem.lean`, used in
     `BSDBridge.strongBSD_curve11a1_of_tamagawa`).
   - A route through level 11: the twisted sums `Σ_{a mod 3} χ₋₃(a) φ₁₁(τ + a/3)` over CM points of
     conductor `3n` (discriminant `−72` for `n = 1`). This needs the level-11 CM machinery at
     conductors divisible by 3.
   - The 37b1 precedent takes such a system as a hypothesis (`Bridge37b.strongBSD_curve37b1_of_heegner`).
     That pattern was not followed here, because item 4 cannot be supplied by a hypothesis that
     avoids the conclusion.
2. **`RhoBarSurjective E₉₉ p`.**
   - `LocalTamagawa.rhoBarSurjective_of_natAbs_disc` needs semistability; for `E₉₉`, `gcd(c₄, Δ) = 9`.
   - Mathematically `ρ̄_{E₉₉,p} = ρ̄_{11a3,p} ⊗ χ₋₃`. The image of the twist contains `SL₂(𝔽_p)` and
     has surjective determinant when `ρ̄_{11a3,p}` is surjective (`p ≠ 5`).
   - Formalising this needs the `χ₋₃`-twisted Galois isomorphism `E₉₉[p] ≅ 11a3[p]` over
     `ℚ(√−3)` (`C99` is defined over `ℂ`).
3. **`DescentClassesVanishAt` at the places above 3 (additive) and 11.** The corpus proves these for
   semistable curves.
4. **The primes `p = 3`, `5` and `11`.**
   - `p = 5`: `E₉₉` has a rational 5-isogeny (isogeny class degrees `1, 5, 25`), so `ρ̄₅` is
     reducible.
   - `p = 3, 11` divide the conductor.
   - Each needs its own descent. The 5-isogeny descent runs over the kernel `ℤ/5(χ₋₃)`, that is,
     over `ℚ(√−3)`. There is no rational 3-isogeny, so `p = 3` needs a full 3-descent.
   - None of these is in the corpus or TauCeti.

Bertolini–Darmon was not used as a hypothesis: it is not in the corpus or TauCeti (search below), and
the brief's conditions for a named hypothesis would still leave `p = 3, 5` open.

## Search record

- **Octo** (Mathlib corpus; no local database hits):
  - "period lattice of a Weierstrass curve under a change of variables"
  - "Tamagawa number of an elliptic curve with additive reduction"
  - "Weierstrass equation is minimal if valuation of discriminant is less than 12"
  - "torsion points of an elliptic curve inject into the reduction modulo a prime"
  - "Selmer group of an elliptic curve bounded by Heegner point Kolyvagin"
  - "index of the image of multiplication by n bounded by product of indices of an isogeny and its
    dual" (returned `AddSubgroup.index_map`, used)
  - "local solubility of the quartic N^2 = d M^4 + a M^2 e^2 + c e^4 over the p-adic numbers"
    (nothing relevant)
  - "rank of an elliptic curve with a rational 2-torsion point via descent by 2-isogeny exact formula"
    (only `twoTorsionPolynomial` lemmas)
- **Greps** in `tau-track/.lake/packages/TauCeti` and `tau-track/TauTrack`:
  - `Bertolini`, `BertoliniDarmon`: no matches.
  - Tamagawa numbers of type `IStar 0`: only TauCeti's worked example 32a1.
  - A residue lemma `∃ n : ℤ, ϖ ∣ x − n`: none, so `exists_intCast_dvd_sub` was built.
  - `L(f ⊗ χ₋₃, 1)`: found as `Linkups.GrossPeriods.sqrt_mul_L_twist_eta11`, used.
  - Heegner systems: level 11 only.
  - Middle-term quartic obstructions (`M ^ 2 * e ^ 2` across `CongruentDescent`, `IsogenyBSD`,
    `NeumannSetzer`, `Level73`): only `IsogenyBSD.not_exists_quartic_padic2_of_v2_one_and_a_mod_four`.
    It needs `b = 16b₀` with `b₀` odd, which fails for `b′ = −2304`, so the `₃` lemmas above were built.

## Numerics (`scripts/numerics/corners/bsd99/bsd99_invariants.py`)

**Asserted** (exact):

For `E₉₉`:
- minimal model and twist identity with 11a3; conductor 99; `Δ_min = −3⁶·11`;
- Kodaira types and `c₃ = c₁₁ = 1` (PARI `elllocalred`);
- the changes of variables `C3`, `C11` and the residue cubic;
- trivial torsion; `#E(𝔽₅) = 7`, `#E(𝔽₇) = 10`;
- root number +1; `ellrank` gives 0;
- the `χ₋₈` twist has conductor 6336 and root number −1.

For `E₈₀₁` and `E₁₀₁₇`:
- the twist identities with the Neumann–Setzer curves `[1, 1, 0, 4, 5]` and `[1, −2, 0, 4, −7]`;
- conductors 801 and 1017; torsion `ℤ/2`;
- the changes of variables to `E_{30,801}` and `E_{−42,1017}`;
- the full Selmer tables: explicit local points for the kept `d`, and the Lean criteria for the
  rest;
- `ellrank` gives 0.

**Printed** (floats): `Ω(E₉₉) = L(E₉₉, 1) = 1.6844963329…`; the analytic ranks; the Heegner point and
`Ш_an` of the `χ₋₈` twist; the Tamagawa products (4 and 4) of `E₈₀₁` and `E₁₀₁₇`.
