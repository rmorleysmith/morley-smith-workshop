# The rank ladder in Lean, round three: the −139 trace by geometry, and rung 1 at level 11

Written 17 Dec 2026. This document records five new modules on the lane `lane/rank-ladder-3`:

- `tau-track/TauTrack/RankLadder/Rung3/Line139.lean`;
- `tau-track/TauTrack/RankLadder/Rung3/Trace139.lean`;
- `tau-track/TauTrack/RankLadder/Rung1/Level11.lean`;
- `tau-track/TauTrack/RankLadder/Rung1/Twist11m19.lean`;
- `tau-track/TauTrack/RankLadder/Rung1/Twist11m43.lean`.

Round two is `docs/RANK-LADDER-LEAN-2.md` (STRUCTURES 1.342). No existing Lean file was edited.

## 1. Results

1. **The Heegner trace of discriminant −139 on 37b1 vanishes, by geometry, given Shimura reciprocity.**
   - The three Heegner points lie on one line of `37b1` (an exact theorem).
   - If their `x`-coordinates are distinct, the chord law gives a trace of `0`.
   - The `x`-coordinates are distinct once the elementary symmetric functions of `x₀, x₁, x₂` lie in
     `K = ℚ(√−139)`. This is the named hypothesis `ShimuraReciprocity139`.
   - That hypothesis replaces Kolyvagin's theorem (`KolyvaginRankOne139`, round two) as the input for the
     torsion of the trace. Weak BSD for `37b1 ⊗ χ₋₁₃₉` now follows from `ShimuraReciprocity139` and
     `GrossZagier bridge37b`.
2. **Rung 1 at level 11 over `ℚ(√−19)` and `ℚ(√−43)`, unconditionally.** For `E = 11a1` and `D = −19, −43`,
   with `K = ℚ(√D)` and every prime `p ≠ 2, 5, 11`:
   - `rank E(K) = 1` and `Ш(E/K)[p] = 0`;
   - `rank E(ℚ) = 0` and `Ш(E/ℚ)[p] = 0`;
   - `rank E^{(D)}(ℚ) = 1` and `Ш(E^{(D)}/ℚ)[p] = 0`.
3. **Weak BSD for `11a1 ⊗ χ₋₁₉` (conductor 3971) and `11a1 ⊗ χ₋₄₃` (conductor 20339), with no hypothesis.**
   - `ord_{s=1} L(E^{(D)}, s) = rank E^{(D)}(ℚ) = 1`.
   - Each comes from a rung-1 `RungCertificate`: an exact `L′ ≠ 0` certificate checked by the kernel, plus the
     rank from item 2.
   - The corpus now has four rank-one twists with weak BSD from a certificate: `M17`, `M19` (round two),
     `11a1 ⊗ χ₋₁₉` and `11a1 ⊗ χ₋₄₃`.

The coordinator's brief asked for `HeegnerBase11` to be built at `−19` and `−43`. The corpus already has both:
`heegnerBase_Kneg19` and `heegnerBase_Kneg43` in `Heegner/Level11HeegnerFields.lean`, together with the
non-divisibility lemmas `heegnerPointNeg19_not_mem_nsmul` and `heegnerPointNeg43_not_mem_nsmul`. They are
reused here, not rebuilt.

## 2. Rung 3: the −139 trace (`RankLadder/Rung3/`)

Notation:

- `K = ℚ(√−139)`, of class number 3, and `w = √−139`.
- The Heegner forms of `Neg139.heegnerQ` are `[37, 3, 1]`, `[185, −71, 7]` and `[185, 151, 31]`.
- Their roots are `τ₀ = (−3 + w)/74`, `τ₁ = (71 + w)/370` and `τ₂ = (−151 + w)/370`.
- `t = (η(τ)/η(37τ))²`, and `37b1 : y² + y = x³ + x² − 23x − 50`.

### 2.1 `Line139.lean`

- `C37b_eq_line`: **`C = (5 − 2t)·A − (t² + 3t + 22)·d²`**, on all of `ℍ`, for the weighted coordinates
  `(A37b, C37b)` and the denominator `d = t + 1` of `HeegnerDenom.Instance37b`.
- The proof is a weight-22 Sturm certificate (`sturm22_line`).
- Where `d ≠ 0` this says that `param(τ) = (A/d², C/d³)` satisfies
  `y = (5 − 2t)·x·d⁻¹ − (t² + 3t + 22)·d⁻¹`.
- At a point where `t` is constant, the image of the fibre therefore lies on a line.

### 2.2 `Trace139.lean`

1. **The three points share the value of `t`.**
   - `γᵢ τᵢ = 37 τᵢ` (`γ0_smul`, `γ1_smul`, `γ2_smul`) for `γ₀ = (−3 −1; 1 0)`, `γ₁ = (34 −7; 5 −1)` and
     `γ₂ = (−77 −31; 5 2)` in `SL₂(ℤ)`.
   - All three have automorphy factor `(−3 + w)/74` and multiplier exponent `6` of `η²`.
   - Hence **`t(τᵢ) = λ = (3 + w)/2`** (`t37_τ`), a root of `X² − 3X + 37`.
   - So the Heegner divisor is the fibre `t⁻¹(λ)`. This works because `37 = N(λ)`: both primes above 37 are
     principal.
2. **The line.** `line_τ` and `Fw_xH`:
   - the three points `param(τᵢ)` lie on `(5 + w) y = 2(2 − w)(x + 3)`;
   - their `x`-coordinates are roots of one cubic `F` over `K`.
3. **The chord law.**
   - `sum_three_eq_zero_of_collinear` holds for any field and any Weierstrass curve: three nonsingular points with
     distinct `x` on one line sum to `0`.
   - `heegnerTrace_eq_zero_of_ne`: the trace is `0` when the `xᵢ` are pairwise distinct.
4. **`F` has no root in `K`** (`Fw_ne_zero_of_inK`).
   - `D³ F((A + Bw)/D) = P + wQ` with integral cubics `P`, `Q` (`Pg`, `Qg`).
   - `P ≡ Q ≡ 0 (mod 5)` has only the trivial solution (`pq_mod_five`, a kernel check over `ZMod 5`).
   - A descent on `|D|` then gives the result (`no_solution`).
5. **Distinctness.**
   - `ShimuraReciprocity139`: the three elementary symmetric functions of `x₀, x₁, x₂` lie in `K`.
   - A repeated root would then lie in `K` (`inK_of_double`), contradicting item 4. This is
     `xH_pairwise_ne_of_shimura`.
6. **Consequences.**
   - `heegnerTrace_eq_zero_of_shimura`: the trace is `0`.
   - `kolyvaginRankOne139_of_shimura`: round two's named hypothesis holds.
   - `ord_139_eq_three_of_shimura`: `ord_{s=1} L(f_b ⊗ χ₋₁₃₉, s) = 3`.
   - `weakBSD_EQ_of_shimura`: weak BSD for `37b1 ⊗ χ₋₁₃₉`. Both of the last two also take `GrossZagier bridge37b`.

Numerically (`scripts/numerics/rank_ladder/trace139_line.py`, PARI), the three points are approximately
`(6.463 + 3.063i, …)`, `(−3.310 + 0.102i, …)` and `(−2.692 + 0.0016i, …)`. The `x`-coordinates are visibly
distinct, and each point lies on the line with a residual below `10⁻⁷⁴` at 60 digits. Their sum, computed by
`elladd`, has coordinates of size `10¹⁵⁰` and `10²²⁶`: this is the point at infinity up to rounding. The same
script asserts `P`, `Q` and the mod-5 statement exactly. The numerics are printed, not asserted.

### 2.3 Why `ShimuraReciprocity139` is not discharged from the corpus

The corpus has Shimura reciprocity at Heegner points:

- `HeegnerBridge.artin_heegnerValue` with `psi_heegnerValue`;
- `HeegnerDenom.DenomBridge.FrickeBezout.point` with `artin_smul_point`, for the coordinates of `denom37b`.

Each reads a Heegner point through the pair `(j(τ), j(Nτ))`, and each needs the hypothesis
`hnd : H.cls ≠ H.cls'`, that the classes of `𝔫` and `𝔫'` in `Pic(O_f)` differ. **The field `K = ℚ(√−139)` at
`N = 37` and conductor `f = 1` blocks it:**

- `37 = N((3 + √−139)/2)`, so `𝔫 = (λ)` and `𝔫' = (λ̄)` are both principal;
- so `cls 𝔫 = cls 𝔫' = 1` and `hnd` fails;
- so the Heegner points for `𝔫` and for `𝔫'` above a class `c` have the same image `(j(c), j(c))`, and no
  rational expression in `(j, j₃₇)` separates them.

The corpus's non-degeneracy lemma `HeegnerBridge.cls_ne_cls'_of_lt` needs `f²·139 > 4·37²`, that is `f ≥ 7`.
Such a conductor gives Heegner points over a larger ring class field, not the three points above.

The function `t` does separate the two families: `t = λ` at the `𝔫`-points and `t = λ̄` at the `𝔫'`-points.
A version of the `RatExpr` machinery in `(j, t)` in place of `(j, j₃₇)` would remove the obstruction. The corpus
does not have one, and it was not built in this round.

## 3. Rung 1 at level 11 (`RankLadder/Rung1/`)

### 3.1 `Level11.lean`

- `rung1_level11`: **the rung-1 rule at level 11** for any `B : HeegnerBase11 K hK` with `(disc K / 11) = 1`,
  any prime `p ≠ 2, 5, 11`, and `y_K ∉ p·E(K)`.
  - Conclusions: `rank E(K) = 1`, `Ш(E/K)[p] = 0`, `rank E(ℚ) = 0`, `Ш(E/ℚ)[p] = 0` and `rank E^K(ℚ) = 1`.
  - Inputs, all already in the corpus:
    - `Kolyvagin.kolyvagin_rank_and_sha_over_K_of_good`;
    - `Index11.kolyvagin_11a1_of_heegnerPoints_of_ne_eleven`;
    - `mkRingClassHeegnerPoints`, `localCondition_curve11a2` and `LargeImage.torsionCoeff_surjective_11a1`;
    - the rank sum `Zeta12.finrank_point_eq_add_finrank_quadraticTwist_of_numberField`.
- `rung1_neg19` and `rung1_neg43`: the rule at `ℚ(√−19)` and `ℚ(√−43)` for every `p ≠ 2, 5, 11`, with no
  hypothesis. They use `heegnerBase_Kneg19` and `heegnerBase_Kneg43`.
- `finrank_point_K_neg19/43`, `sha_K_neg19/43_eq_bot` and `finrank_point_twist_neg19/43` are the parts of the
  rule stated separately.
- `twistModel_neg19_rank_and_sha` and `twistModel_neg43_rank_and_sha`: for the descent models
  `S48.twistModel D`, `rank = 1`, `Ш[p] = 0` and trivial `p`-torsion. They are carried across
  `Index11.twistChange` with the points `twistGenNeg19` and `twistGenNeg43` and
  `TwistFamily.finrank_eq_one_and_sha_eq_bot_of_twist`.

### 3.2 `Twist11m19.lean` and `Twist11m43.lean`

Both files are generated by `scripts/numerics/rank_ladder/gen_twist11_rung1.py`, which asserts every inequality of
the certificate in exact rational arithmetic before writing the file.

| | `D = −19` | `D = −43` |
|---|---|---|
| minimal model `curveE` | `[0, 1, 1, −3730, 157593]` | `[0, 1, 1, −19106, 1834807]` |
| `Δ` | `−11⁵·19⁶` | `−11⁵·43⁶` |
| conductor | 3971 | 20339 |
| from `curve11a2.quadraticTwistOf 1 n` | `n = 5`, change `(1, −6, 0, 10)` | `n = 11`, change `(1, −14, 0, 22)` |
| from `S48.twistModel D` | change `(2, −24, 0, 4)` | change `(2, −56, 0, 4)` |
| terms `M` | 60 | 200 |
| negative `aₘ`, `2 ≤ m ≤ M` | 31 | 94 |
| tangent points of `log` | 2 for `m ≤ 25`, 1 beyond | 4 for `m ≤ 12`, 2 for `13 ≤ m ≤ 57`, 1 beyond |
| `ℓ ≤ J(x)` | 16.42 | 36.30 |
| tail plus negative part | 6.23 | 28.22 |
| `L′(E, 1)` (PARI) | 7.5139… | 11.8814… |

- `LFunction_EQ`: `aₙ(E) = (n/q)·aₙ(11a1)`, from `RankTwoTwist.Rule.LFunction_twist`. `vL_eq` checks the first
  `M + 1` coefficients against `Tables.tbl11` with a light `decide +kernel`.
- `finrank_point_EQ` and `sha_EQ_eq_bot`: `rank E(ℚ) = 1` and `Ш(E/ℚ)[p] = 0` for `p ≠ 2, 5, 11`. They are
  transported from `twistModel_neg{19,43}_rank_and_sha` along the change of variables, using
  `Zeta12.rts_rank_point_smul` and `S56.ShaTransfer`.
- `series_pos`: `Σₘ aₘ(E) J(m x) > 0` at `x = 2π/√N_E`, by `TwistFamily.DerivSeries.series_pos_of_certificate`.
  - `J(x) ≥ ℓ` uses five chords of `log` (`TwistFamily.le_J_of_bounds`).
  - `J(m x) ≤ Uₘ` at the negative terms uses tangents of `log` (`TwistFamily.J_mul_le_of_bounds`).
  - The tail `m > M` uses `|aₘ| ≤ m²`.
  - The final inequality `cert` is one `decide +kernel` over `ℚ`.
- `rungCert`: the `RankLadder.RungCertificate` with level 11, `f = eta11Form`, `D = −q`, parity 1 and `j = 0`.
  The sign is `χ₋q(−11) = −1`, because 11 splits in `ℚ(√−q)` (`chi_neg_natCast` at `k = 8` for `q = 19` and
  `k = 32` for `q = 43`).
- `ord_EQ`: **`ord_{s=1} L(f₁₁ ⊗ χ₋q, s) = 1`**.
- `weakBSD_EQ`: **`ord_{s=1} L(E, s) = rank E(ℚ) = 1`**, with no hypothesis.

At `−43`, a single tangent point (`a = 1` for all `m`) does not close the certificate. The exact margin is
negative, about `−14.6`. Moving the tangent point with `m` closes it with margin 8.08.

## 4. Named hypotheses

1. **`Trace139.ShimuraReciprocity139`** (new).
   - Statement: `InK (x₀ + x₁ + x₂) ∧ InK (x₀x₁ + x₀x₂ + x₁x₂) ∧ InK (x₀x₁x₂)`.
     - `xᵢ = A37b(τᵢ)/d37b(τᵢ)²` is the `x`-coordinate of `bridge37b.param(τᵢ)`.
     - `InK z` means `z = a + b√−139` with `a, b ∈ ℚ`.
   - Why it is true: the three points form one orbit of `Gal(H/K)` on `X₀(37)` (Shimura reciprocity for the
     Heegner points of conductor 1 attached to `𝔫`), and `x` has rational `q`-expansion, so these symmetric
     functions are fixed by `Gal(H/K)`.
   - It does not contain the conclusion: it says nothing about the group law, the line or the trace.
   - Sources:
     - G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton (1971), Theorem 5.4
       and §6.8;
     - B. Gross, *Heegner points on `X₀(N)`*, in *Modular Forms* (Durham, 1983), Ellis Horwood (1984), 87–105, §1;
     - B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), §II.1.
2. **`GrossZagier bridge37b`** (unchanged from round two), used only for `ord = 3` and weak BSD at `−139`.

Kolyvagin's theorem (`KolyvaginRankOne139`) is no longer a hypothesis of the −139 results. It is now a consequence
(`kolyvaginRankOne139_of_shimura`).

The level-11 results have no named hypothesis.

## 5. Open items, and where each stopped

1. **`ShimuraReciprocity139` is not proved.** The reason is §2.3: the corpus's reciprocity needs
   `cls 𝔫 ≠ cls 𝔫'` in `Pic(O_f)`. At `K = ℚ(√−139)`, `N = 37` and `f = 1` both classes are trivial, because
   `37 = N((3 + √−139)/2)`.
2. **`Ш[p]` for `p = 2, 5, 11` at level 11.** These primes are excluded by the inputs:
   - `p = 2`: excluded by the Kolyvagin framework (`hp2`);
   - `p = 5`: `ρ̄_{E,5}` is not surjective, because `11a1` has a rational 5-isogeny
     (`torsionCoeff_surjective_11a1` needs `p ≠ 5`);
   - `p = 11`: excluded by `localCondition_curve11a2`, the place of bad reduction.

   So the strong BSD formula for the two twists is not reached.
3. **Depth `n` (`Ш[p^∞]`) at level 11: not attempted.** The corpus does not give it without new infrastructure.
   - The depth-`n` constructors (`HeegnerDenom.ringClassHeegnerPointsDeepOfBase(Away)` and
     `ringClassHeegnerPointsDeepOfHeckeBase(Away)`/`DenomBase`) take a holomorphic `ModularBridge N W` or a
     `DenomBridge`, with a Fricke relation and a class-number-one base datum.
   - At level 11 the corpus has only the level-specific `HeegnerBase11` / `mkRingClassHeegnerPoints`, which
     produce `RingClassHeegnerPoints` (depth one). It has no `ModularBridge 11` or `DenomBridge 11` (listing in
     §6).
4. **Rung 4: not started**, as instructed.

## 6. Searches (17 Dec 2026)

- `grep -rln "Shimura reciprocity|shimuraReciprocity|ShimuraReciprocity"` over `TauTrack` and TauCeti, at 02:22 UTC,
  found five files:
  - `HeegnerBridge/Heegner.lean`, `HeegnerBridge/CMValues.lean`, `Heegner/Level11HeegnerSystem.lean` and
    `RankThree/GrossZagier.lean`;
  - and this round's `Trace139.lean`.

  The first two are the `(j, j_N)` reciprocity of §2.3.
- octo, "Galois group of Hilbert class field acts on Heegner points Shimura reciprocity class number": Mathlib
  generalities only (`NumberField.classNumber`, `IsGaloisGroup`, `HeckeCharacter`).
- `ModularBridge` instances (`grep ": ModularBridge|ModularBridge 37|ModularBridge 11"`):
  - `KolyvaginDeep/Bridge37a.lean` (`bridge37a`);
  - the generic `HeegnerBridge/Instances/GenusOneBridge.lean` (used at 17 and 19);
  - private trivial bridges in `HeegnerDenom/BaseOneCoord.lean` and `FrobCongDenom.lean`;
  - none at level 11.

  The `DenomBridge` instances are `denom37b` and `denom113`.
- `RingClassHeegnerPointsDeep` constructors: `HeegnerDenom/SystemOneDeep.lean`, `HeegnerDenom/SystemHeckeDeep.lean`,
  and the instance in `KolyvaginDeep/BasePoint37a.lean`. There is no `Deep` module under `Heegner/`, `Index11/` or
  `HeegnerBridge/`.
- `IsHeegnerPoint` is established only through `exists_heegnerTau` and the class-number-one base data. No module
  identifies an explicit `τ` at class number greater than one.

## 7. Builds and axioms

Each module was rebuilt from a deleted `.olean`, one at a time, under
`systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0` with `LEAN_NUM_THREADS=2`:

| module | MAXRSS (KB) | wall (s) |
|---|---|---|
| `RankLadder.Rung3.Line139` | 5,986,200 | 6.9 |
| `RankLadder.Rung3.Trace139` | 6,114,664 | 7.7 |
| `RankLadder.Rung1.Level11` | 5,777,428 | 8.0 |
| `RankLadder.Rung1.Twist11m19` | 6,126,916 | 7.9 |
| `RankLadder.Rung1.Twist11m43` | 6,557,084 | 9.1 |

MAXRSS includes the memory-mapped `.olean` files of the imports. All builds completed inside the cap.

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of the following:

- `Line139`: `C37b_eq_line`;
- `Trace139`: `sum_three_eq_zero_of_collinear`, `heegnerTrace_eq_zero_of_ne`, `Fw_ne_zero_of_inK`,
  `xH_pairwise_ne_of_shimura`, `heegnerTrace_eq_zero_of_shimura`, `kolyvaginRankOne139_of_shimura`,
  `ord_139_eq_three_of_shimura`, `weakBSD_EQ_of_shimura`;
- `Level11`: `rung1_level11`, `rung1_neg19`, `rung1_neg43`, `twistModel_neg19_rank_and_sha`,
  `twistModel_neg43_rank_and_sha`;
- `Twist11m19` and `Twist11m43`: `weakBSD_EQ`, `ord_EQ`, `sha_EQ_eq_bot`, `cert`.

None of the five files contains `sorry`, `axiom` or `native_decide`.

## 8. Commits (`lane/rank-ladder-3`)

- `004018ca`: `Rung3/Line139`.
- `93c4b09b`: `Rung3/Trace139`.
- `c335cbc5`: `Rung1/Level11`.
- `edbd8409`: `Rung1/Twist11m19`.
- `1cf4d056`: `Rung1/Twist11m43` and the witness scripts `scripts/numerics/rank_ladder/{gen_twist11_rung1,trace139_line}.py`.
- This report, together with the docstring of `Trace139` on §2.3: the commit after `1cf4d056`.
