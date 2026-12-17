# The rank ladder in Lean, round four: distinct Heegner points at −139, rung 1 at 17 and 19, rung 4 at −30199

Written 17 Dec 2026, lane `lane/rank-ladder-4`. Continues `docs/RANK-LADDER-LEAN-3.md`. New Lean files are in
`tau-track/TauTrack/RankLadder/Rung3/`, `Rung1/` and `Rung4/`; scripts are in `scripts/numerics/rank_ladder/`.
Every theorem named below depends only on `propext`, `Classical.choice` and `Quot.sound` (`#print axioms`). No
`sorry`, `axiom` or `native_decide` occurs in the new files.

## Summary

| target | result | hypotheses |
|---|---|---|
| −139: the three Heegner `x`-coordinates | **distinct, proved** (`Rung3.Distinct139.xH_pairwise_ne`) | none |
| −139: Heegner trace, Kolyvagin at rank one | **`heegnerTrace = 0`, `KolyvaginRankOne139`, proved** | none |
| weak BSD for `37b1 ⊗ χ₋₁₃₉` | `Rung3.Distinct139.weakBSD_EQ` | `GrossZagier bridge37b` only |
| rung 1 at 17 and 19 | rule over `ℚ(√−2)`; weak BSD for `M17`, `M19` (`Rung1.Level17_19`) | none |
| rung 4 at `17a1 ⊗ χ₋₃₀₁₉₉`: amplitude | **`t_D = 0`**, `e(D) = (120, 120)`, Gross point `= 80 ·` equilibrium | none |
| rung 4: rank | **`rank ≥ 4`** (`Rung4.Neg30199.four_le_finrank_point_TQ`) | none |
| rung 4: order | `ord_{s=1} L(f₁₇ ⊗ χ₋₃₀₁₉₉, s) ≥ 2` | Gross's Prop. 6.4 at `D = −30199` |

`ShimuraReciprocity139` (round three) is no longer used. **At rank three, the weak BSD statement for
`37b1 ⊗ χ₋₁₃₉` now rests on one input, `GrossZagier bridge37b`: the Gross–Zagier formula for 37b1. This is a
classical theorem** (B. Gross and D. Zagier, Invent. Math. 84 (1986); in the generality of Shimura curves,
X. Yuan, S. Zhang and W. Zhang (2013)). It is stated in the corpus for a period bridge
(`RankThree.GrossZagier`).

## 1. The −139 Heegner points: distinct `x`-coordinates (target 1)

**What round three left open.** The images of the three Heegner points `τ₀, τ₁, τ₂` of discriminant `−139` on
37b1 lie on one line (`Rung3.Trace139`). So their `x`-coordinates `xᵢ = A(τᵢ)/d(τᵢ)²` are roots of one cubic
`F` over `K = ℚ(√−139)` (`Fw_xH`), and the Heegner trace is zero once the `xᵢ` are distinct. Round three took the
distinctness from `ShimuraReciprocity139`.

**The relation (`Rung3.Rel139`).** Write `f_a` and `f_b` for the newforms of 37a1 and 37b1. `x_b = A/d²` satisfies
the quadratic

  `(f_a² − f_b²)² A² + 8(f_a² − 2f_b²)(f_a² + f_b²) A d² + (20f_a⁴ + 44f_a²f_b² + 64f_b⁴) d⁴ = 0`.

As modular forms, `φ = 2f_a` and `φ_b = 2f_b`, and the identity holds in weight 16 at level 37. It is proved below
Sturm's bound (50) from a certificate checked by the kernel (`sturm16_rel`). It extends to every `τ ∈ ℍ` by
continuity (`rel_A_d`).

**The separating quantity (`Rung3.Distinct139`).** Reduce `a²F` modulo the quadratic `a x² + b x + c`. This gives
`l₁ x + l₀ = 0` with

  `l₁ = f₃(b² − ac) − f₂ab + f₁a²`, `l₀ = f₃bc − f₂ac + f₀a²` (`l_rel`).

If `xᵢ = xₖ`, then `Δᵢₖ = l₀ᵢ l₁ₖ − l₀ₖ l₁ᵢ = 0` (`xH_ne_of_delta`).

**The enclosures.** The discs have integer centres at scale `2¹⁰⁰`, and the kernel evaluates every operation
(`Rung3.Ball`). The inputs are enclosed as follows:
- `π` from `Real.pi_gt_d20` and `Real.pi_lt_d20`, and `√139` by an integer square root;
- `q(τ) = e^{2πiτ}` by the Taylor polynomial of degree 40, with remainder `Complex.exp_bound'`;
- `f_a(τ)` and `f_b(τ)` by their coefficients for `n ≤ 140`, using `Table37a`, the corpus table `Neg139.tbl37b`
  and the modularity of 37a1 and 37b1 in the corpus. The tail is bounded through `|aₙ| ≤ n²` by
  `Σ_{n≥L} n²ρⁿ ≤ L⁴ρ^L/(L² − (L+1)²ρ)`.

At `τ₁` and `τ₂`, `|q| ≈ 0.8186`. The three discs exclude `0`:

| | centre modulus | radius |
|---|---|---|
| `Δ₀₁` | `9.15·10⁷` | `5.0·10⁴` |
| `Δ₀₂` | `6.01·10⁹` | `5.0·10⁴` |
| `Δ₁₂` | `2.98·10¹³` | `1.4·10¹¹` |

**Theorems.**
- `xH_pairwise_ne`: `x₀, x₁, x₂` are pairwise distinct.
- `heegnerTrace_eq_zero` and `htors`: the trace is zero, hence torsion.
- `kolyvaginRankOne139`: `KolyvaginRankOne139` holds, because its hypothesis is false.
- `ord_139_eq_three (hGZ)`: `ord_{s=1} L(E, s) = 3`.
- `weakBSD_EQ (hGZ)`: `ord_{s=1} L(E, s) = rank E(ℚ)` for `E = 37b1 ⊗ χ₋₁₃₉`.

**Witness.** `gen_distinct139.py` does three things:
- it checks the weight-16 identity on theta series to `q⁶⁰`;
- it writes `Table37a.lean` and `Discs139.lean`, cross-checked against PARI's `ellan`;
- it runs the same disc arithmetic in exact integers, asserting every remainder condition and every
  exclusion of `0`.

## 2. Rung 1 at levels 17 and 19 (target 2)

**The fields.**
- The class-number-one fields in which `17` splits are `ℚ(√−1)`, `ℚ(√−2)`, `ℚ(√−19)`, `ℚ(√−43)` and `ℚ(√−67)`.
- For `19` they are `ℚ(√−3)`, `ℚ(√−2)` and `ℚ(√−67)`.

**What the corpus has.** A search of `HeegnerBridge/Instances/` and `BSDBridge/StrongBSDCurves` finds Heegner
systems for 17a1 and 19a1 with an explicit base point only over `K = ℚ(√−2)`:
- `ringClassHeegnerPoints17Base` and `ringClassHeegnerPoints19Base`;
- the CM evaluations `HeegnerBase17` and `HeegnerBase19`.

**Why the other fields are missing.**
- The generic constructors `ringClassHeegnerPoints17_of_field` and `ringClassHeegnerPoints19_of_field` need the
  classes of `𝔫` and `𝔫'` in `Pic(O_K)` to differ. That fails when `Pic(O_K)` is trivial.
- A `HeegnerBaseOne` needs the value of the modular parametrisation at the CM point. The corpus computes it only
  at `−8`.
- `D = −4` and `D = −3` are excluded by the Heegner set-up (`hdiscr`).

**`Rung1.Level17_19`.** This module gives the rule over `ℚ(√−2)` in the shape of `Rung1.Level11.rung1_level11`:
- `rung1_level17`: at every odd prime `p`,
  - `rank 17a1(K) = 1` and `Ш(17a1/K)[p] = 0`;
  - `rank 17a1(ℚ) = 0` and `Ш(17a1/ℚ)[p] = 0`;
  - `rank M17(ℚ) = 1` and `Ш(M17/ℚ)[p] = 0`.
- `rung1_level19`: the same for 19a1 and `M19`, at `p ≠ 2, 3`.
- `ord_and_weakBSD_M17` and `ord_and_weakBSD_M19`: `ord_{s=1} L(f ⊗ χ₋₈, s) = 1` and weak BSD, with no
  hypothesis. These come from the corpus's `L′` certificates (`TwistFamily.Deriv17` and `Deriv19`) and the
  ladder certificates.

**The generator with the level as argument.** `gen_twist_rung1.py LEVEL D [out.lean]`:
- **Level 11, `D = −19, −43`.** It reproduces `Rung1/Twist11m19.lean` and `Twist11m43.lean` byte for byte
  (checked by `diff`).
- **Levels 17 and 19, `D = −8`.** It re-checks the constants of `Deriv17.cert17` and `Deriv19.cert19` in exact
  arithmetic (enclosures, table, tangent points and the inequality). It also finds its own certificate (`M = 20`
  and `M = 25`).
- **Other `(LEVEL, D)`.** It checks the certificate and prints the parameters. It writes no Lean module, because
  the rank side needs a Heegner system over `ℚ(√D)`.

The other class-number-one fields give these results `[script]`:

| `(N, D)` | `L′(f ⊗ χ_D, 1)` | `J`-series certificate (`M ≤ 600`) |
|---|---|---|
| (17, −19) | 4.5033 | holds, `M = 70` |
| (17, −43), (17, −67), (19, −67) | — | **fails** |

The certificate fails at the larger conductors because it drops the positive terms. A two-sided bound would be
needed there. At all four, the rank side is missing in any case.

## 3. Rung 4 at `17a1 ⊗ χ₋₃₀₁₉₉`

`D = −30199 = −13 · 23 · 101` (`h(D) = 80`); `17` is inert in `ℚ(√D)`. The twist has rank 4 by `ellrank`
(`docs/RANK-BEYOND-THREE.md`, STRUCTURES 1.349).

### 3.1 The amplitude vanishes (`Rung4.Geometric17m30199`)

**The count.** `eᵢ(D) = #{y : yᵀ S₁₇,ᵢ y = 30199}` over the boxes `103 × 42 × 42` and `73 × 59 × 42` would cost
1.4 million evaluations per form. `Rung4.Slices` instead solves the first coordinate by the quadratic formula on
each line `(·, b, c)`:
- `4A(Q − n) = (2Aa + B)² − Δ` (`four_mul_tf_sub`);
- at most two roots `(±⌊√Δ⌋ − B)/2A`, with `⌊√Δ⌋` from Newton's iteration and checked by the kernel
  (`sliceCount_eq`).

The cost falls to 7225 and 10115 lines. These are split into four chunks of lines per form, each one kernel
check (`ternCountSlices_eq_chunks`).

**Theorems.**
- `emb17_m30199`: **`e(−30199) = (120, 120)`**.
- `amp_m30199`: **`t_D = Σᵢ ψᵢ eᵢ(D) = 120 − 120 = 0`**, for `ψ = (1, −1)`.
- `grossPoint_m30199`: the Gross point `c_D = (eᵢ/2wᵢ) = (20, 60)` is **`80 · (1/4, 3/4)`, 80 times the
  equilibrium `(1/wᵢ)/Σ(1/wⱼ)`**, for `w = (3, 1)`. Its mass `80 = (1 − (D/17)) h(D)/#O_D^×` is Eichler's
  count. `h(−30199) = 80` is from PARI and is asserted by the script, not proved in Lean.
- `eichlerVanishing_m30199`.
- `two_le_ord_17_m30199 (hP)`: **`ord_{s=1} L(f₁₇ ⊗ χ₋₃₀₁₉₉, s) ≥ 2`**. It runs through
  `GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp`, using the root number `+1` of `f₁₇` and `L(f₁₇, 1) ≠ 0`.

**The named hypothesis `hP`.** It is Gross's Proposition 6.4 for the Gross point at `D = −30199`: B. Gross, *Heights
and the special values of L-series*, CMS Conf. Proc. 7 (1987). It is the `GrossLevel.input` of level 17, which
every inert `D` of the corpus also carries.
- It is an identity of modular forms of weight 2 and level 17: the height form of `c_D` equals the trace
  `tr(Θ_K · V₁₇Θ_K)`.
- It is true, and it mentions neither `L(f ⊗ χ_D, s)` nor the rank.

**Why `hP` is not discharged here.** The corpus proves Prop. 6.4 below Sturm's bound only for prime `|D|`
(`GrossPrime.PrimeD`), where the interior sum of the trace is genus theory with one prime. At `|D| = 13 · 23 · 101`
it needs genus theory with three primes. Task T022 proves Prop. 6.4 for every `D`. Its completion report exists
on its own branch, but it is not merged into `main`, so it is not used.

### 3.2 Rank at least four (`Rung4.RankLowerOdd`, `Rung4.Curve17m30199`)

**The curve.** `E : y² + xy + y = x³ − x² − 626985976x + 382990407587636` is PARI's minimal model, with
`Δ = −17⁴ · 13⁶ · 23⁶ · 101⁶` and conductor `17 · 30199²`.
- `E` is TauCeti's `17a1.quadraticTwistOf 1 7550` after `(1, −7550, 0, 18875)` (`varT_smul`).
- `E(ℚ)` has a point of order 2, so the parity certificate of `S51.RankLower` does not apply.

**The certificate through `ℓ = 3`.** `Rung4.RankLowerOdd` supplies:
- `dvd_sum_mul_of_sum_zsmul_eq_zero`: an `ℓ`-functional;
- `linearIndependent_of_forall_dvd`: descent by `ℓ`;
- `nsmul_eq_zero_of_not_dvd`: no `ℓ`-torsion from one prime with `ℓ ∤ p·#E(𝔽_p)`, by TauCeti's
  `prime_dvd_mul_of_dvd_addOrderOf`.

**The points and the checks.** The four `ellrank` points are integral on `W = 11·E`:
- `(−62140, 13521892)`, `(63762, 24508693)` and `(268485, 139751872)` on `E`;
- `(41048021/121, 263336339908/1331)`, which needs the scaling.

The kernel checks the following:
- no 3-torsion, since `#W(𝔽₅) = 8`;
- four functionals modulo 3, at `p = 7, 19, 41, 43` with `m = 4, 8, 16, 16`;
- the functional vectors `(1,1,1,2)`, `(1,1,1,1)`, `(1,1,2,0)` and `(1,2,1,1)`, which are independent modulo 3.

**Theorems.**
- `linearIndependent_pointsW`.
- `four_le_finrank_point_EQ`: **`rank E(ℚ) ≥ 4`**, unconditionally.

### 3.3 The inequality form of the rule (`Rung4.Rule17m30199`)

- `LFunction_TQ` and `coeff_twist_eq_LFunction`: **`aₙ(T) = χ_D(n) aₙ(17a1)`**, which are the coefficients of
  `f₁₇ ⊗ χ_D`.
  - Here `T = 17a1.quadraticTwistOf 1 7550`.
  - The proof uses the corpus's `Corners.ShaAmplitude.LFunction_twist_odd` (every odd fundamental `D`) and the
    modularity of 17a1 (`modularity17`).
  - The trace relation at 2 is two kernel counts.
- `rung4_17m30199 (hP)`: **`rank T(ℚ) ≥ 4`**, `L(T, s) = L(f₁₇ ⊗ χ₋₃₀₁₉₉, s)` coefficientwise, and
  **`ord_{s=1} ≥ 2`**.

**What is open at rung 4, and why.**
- **`ord ≥ 4`.** The geometry gives `ord ≥ 2` only, because `t_D = 0` is the first amplitude. The next step is two
  Kolyvagin primes deeper (STRUCTURES 1.349) or a certified `L⁗`. Neither was attempted.
- **`rank ≤ 4`.** `ellrank`'s upper bound is a 2-descent whose class groups are computed under GRH. A Lean proof
  would need a 2-descent over the cubic field of the 2-division polynomial, as at −139.
- **`ord ≥ 2` without `hP`.** This waits on T022 or on genus theory with three primes in `GrossPrime.PrimeD`.

## 4. Depth at 37

Not started. The coordinator made it conditional on time after targets 1–2, and the rung-4 targets came first.

## 5. Named hypotheses in this round

| hypothesis | where | source | status |
|---|---|---|---|
| `GrossZagier bridge37b` | `Distinct139.ord_139_eq_three`, `weakBSD_EQ` | Gross–Zagier (1986) | classical, not proved in the corpus (T020, T002, T001) |
| `GrossProp64 17 latAll17 fund_m30199 c_D` | `Neg30199.two_le_ord_17_m30199`, `rung4_17m30199` | Gross (1987), Prop. 6.4 | classical; T022 (unmerged) |

## 6. Builds

Each new module was rebuilt from a clean state, one module per call, in a scope with `MemoryMax=6G` and
`MemorySwapMax=0`. The peak resident set size includes the memory-mapped `.olean` files, about 5.9 GB for this
import closure.

| module | time | peak RSS |
|---|---|---|
| `Rung3.Rel139` | 15 s | 5.99 GB |
| `Rung3.Ball` | 8 s | 2.25 GB |
| `Rung3.Table37a` | 14 s | 6.16 GB |
| `Rung3.Discs139` | 2 s | 2.06 GB |
| `Rung3.Distinct139` | 21 s | 6.19 GB |
| `Rung1.Level17_19` | 18 s | 5.94 GB |
| `Rung4.Slices` | 17 s | 5.91 GB |
| `Rung4.Geometric17m30199` | 66 s | 6.93 GB |
| `Rung4.RankLowerOdd` | 6 s | 3.13 GB |
| `Rung4.Curve17m30199` | 20 s | 6.00 GB |
| `Rung4.Rule17m30199` | 16 s | 5.94 GB |

**`Geometric17m30199`.** Each chunk of lines is one kernel check, so the kernel's caches are released between
chunks. With the two counts unchunked, the module peaked at 9.2 GB resident.
