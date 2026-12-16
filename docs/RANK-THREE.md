# Rank three: Heegner points, and the rule for twist families (16 Dec 2026)

Checks: `scripts/numerics/rank_three/heegner_rank_three.gp` (`runall()`; it stops with an error on any mismatch).
Context: `docs/RANK-TWO.md` (B1, N1, C3) and `docs/V9-REPORT.md` (routes to the Gross–Zagier formula).

## 1. What rank three needs

For weak BSD at a curve `E` of analytic rank 3 (sign `−1`), the corpus pattern of 1.317 and 1.322 needs four things:

- `L(E, 1) = L″(E, 1) = 0`, which follows from the sign;
- `L‴(E, 1) ≠ 0`, from a one-sided series certificate of the `SecondDeriv` kind;
- `rank E(ℚ) = 3`, by 2-descent;
- **`L′(E, 1) = 0` exactly.**

The last is the whole difficulty. In rank two the exact zero `L(E, 1) = 0` came from modular symbols (389a1, S52) or
from Gross's quaternion sums (1.317, 1.322). Neither has an analogue for `L′`.

The one known route to an exact `L′(E, 1) = 0` is the Gross–Zagier formula (Invent. Math. 84 (1986)). For `K = ℚ(√D)`
with every prime of `N` split, it gives

`L′(E/K, 1) = c·ĥ(y_D)`, where `L(E/K, s) = L(E, s)·L(E^D, s)` and `c ≠ 0` is explicit,

with `y_D ∈ E(K)` the Heegner point. Buhler, Gross and Zagier (Math. Comp. 44 (1985)) proved `ord = 3` for 5077a1
this way: `y_{−7}` is torsion and `L(E^{−7}, 1) ≠ 0`.

## 2. The numerics

**Method.** `y_D = Σ_Q φ(τ_Q)` in `ℂ/Λ_E`. Here:
- `φ(τ) = Σ a_n qⁿ/n` is the modular parametrisation of the optimal curve;
- there is one Heegner form `Q = [A, B, C]` per class of discriminant `D`, with `N | A` and `B ≡ β (mod 2N)`;
- `τ_Q` is the root of `Q` in the upper half-plane.

Enough terms are taken to make the tail below `e^{−70}`. The torsion order is the least `m ≤ 120` with
`m·y_D ∈ Λ_E` to `10⁻²⁵`. Analytic ranks are PARI's.

**5077a1** (`y² + y = x³ − 7x + 6`).
- Sign `−1`, `ord = 3`, `L‴(1)/6 = 1.731850`, `ellrank = [3, 3]`.
- `y_D = 0` exactly, to 30 digits, at **all 38** Heegner discriminants in `[−250, −5]`.
- At `D = −7` (`h = 1`), `L(E^{−7}, 1) = 4.4768 ≠ 0`: Buhler–Gross–Zagier's choice.
- At `D = −19` the twist `E^{−19}` has analytic rank 2, so that discriminant cannot serve.

**Twist families of rank-0 curves** (sign `+1`), at every Heegner `D` in the range. The test is whether `y_D` is
torsion, against the analytic rank of `E^D`:

| curve | `D` range | Heegner `D` | rank-3 twists `(D, h(D))` | mismatches |
|---|---|---|---|---|
| 11a1 | `[−1500, −5]` | 214 | `(−824, 20)`, `(−1007, 30)` | 0 |
| 17a1 | `[−1200, −5]` | 172 | `(−1131, 8)` | 0 |
| 19a1 | `[−1200, −5]` | 177 | — | 0 |
| 37b1 | `[−800, −5]` | 116 | `(−139, 3)` | 0 |
| 67a1 | `[−600, −5]` | 91 | — | 0 |
| 109a1 | `[−500, −5]` | 73 | — | 0 |

At all 843 discriminants, **`E^D` has analytic rank 3 exactly when `y_D` is torsion**. Otherwise the rank is 1. In
each rank-3 case `y_D = 0` in `ℂ/Λ_E`.

**The four rank-three twists.** All have sign `−1`, `ellrank = [3, 3]`, and `#Ш_an = 1` to 38 digits (generators
saturated at primes up to 100).

| twist | minimal model | conductor | tors | `∏c_p` | `Reg` | `L‴(1)/6` | generators |
|---|---|---|---|---|---|---|---|
| `37b1 ⊗ χ₋₁₃₉` | `[0,−1,1,−450823,112971139]` | 714877 = 37·139² | 1 | 12 | 5.121788 | 18.429437 | (1901/4, 19317/8), (649, 9660), (−5279/9, 357425/27) |
| `11a1 ⊗ χ₋₈₂₄` | `[0,−1,0,−438505,202583963]` | 7468736 | 1 | 20 | 9.638331 | 39.185818 | (2438, 116699), (−28931/36, 1283689/216), (6566/25, 1283689/125) |
| `11a1 ⊗ χ₋₁₀₀₇` | `[0,−1,1,−10478506,23650617880]` | 11154539 | 1 | 40 | 43.457955 | 17.758355 | (−937, 180680), (−512, 169944), (31553, 5577269) |
| `17a1 ⊗ χ₋₁₁₃₁` | `[1,−1,0,−879423,20118824090]` | 21745737 | 2 | 128 | 20.286089 | 53.000050 | (−1718, 129532), (−94, 142176), (787082, 697886236) |

5077a1 also has `#Ш_an = 1`.

## 3. The rule

Let `f` be a newform of prime level `N` with sign `+1` and `L(f, 1) ≠ 0`, and let `D < 0` be fundamental and prime to
`N`. The sign of `f ⊗ χ_D` is `χ_D(−N) = −χ_D(N)`, so there are two sides.

- **`N` inert, the definite side** (Gross 1987; in Lean at eight levels, 1.315). The twist has sign `+1`, and

  `√|D|·L(f, 1)·L(f ⊗ χ_D, 1) = 2π²⟨f, f⟩·c_D² / ⟨ψ, ψ⟩`, where `c_D = Σ ψ_i e_i(D)`.

  So `ord ≥ 2` exactly when the quaternion sum `c_D` is 0. This is our rank-two rule (1.322).
- **`N` split, the indefinite side** (Gross–Zagier 1986). The twist has sign `−1`, and

  `L′(f/K, 1) = L(f, 1)·L′(f ⊗ χ_D, 1) = c·ĥ(y_D)`.

  So `ord ≥ 3` exactly when the Heegner point `y_D` is torsion (§2: 843 cases).

In one line, whenever the next derivative is non-zero (in every case computed):

`ord_{s=1} L(f ⊗ χ_D, s) = [N splits in K] + 2·[t_D = 0]`, where `t_D = c_D` on the definite side and `t_D = y_D`
modulo torsion on the indefinite side.

Both `c_D` and `y_D` are coefficients of theta-type objects attached to `f`:
- `c_D` is the `|D|`-th coefficient of Gross's weight-3/2 theta lift `Σ ψ_i θ_{S_i}` (Waldspurger, Kohnen–Zagier).
- The heights `ĥ(y_D)` are, for a curve of sign `−1`, coefficients of the weight-3/2 form of Gross–Kohnen–Zagier
  (Math. Ann. 278 (1987)). In that case all the `y_D` are multiples of one point.

Bruinier and Ono (Ann. of Math. 172 (2010)), for newforms of prime level, put both sides into one harmonic Maass form
of weight 1/2. The coefficients of its shadow give the central values of the twists, and its holomorphic
coefficients are algebraic exactly when the central derivative of the twist vanishes.

**For a curve of sign `−1`** (37a1, 5077a1) the split side carries the information:
`L′(f, 1)·L(f ⊗ χ_D, 1) = c·ĥ(y_D)`, with `y_D ∈ E(ℚ)`.
- At a rank-1 curve, `y_D` is torsion exactly when the twist has `ord ≥ 2`.
- At a rank-3 curve, every `y_D` is torsion (38 of 38 at 5077a1).
- The definite side gives nothing, because Gross's theta lift of `f` is 0.

**Why it stops at three.** The rule gives the parity from the sign and one more bit from `t_D`. Rank 4 would need
`L″(f ⊗ χ_D, 1) = 0` on the definite side where `c_D = 0`. No formula gives it (`docs/RANK-TWO.md`, C3).

## 4. What Lean needs

The rank-three rule has the same shape as `Rule.weakBSD_of_grossTwistCertificate`. A `HeegnerTwistCertificate`
would hold:
- `f` with its Fricke relation, and `D` with `χ_D(N) = +1`;
- `L(f, 1) ≠ 0` (from Gross at an inert discriminant, as in 1.322);
- `y_D` torsion;
- the curve `E` with `a_n(E) = χ_D(n)a_n(f)` (`TwistRule`);
- the series certificate for `L‴` (third-derivative analogue of `SecondDeriv`);
- `rank E(ℚ) = 3` (2-descent);
- **the Gross–Zagier formula at `(f, D)`.**

All but the last are corpus patterns: a certificate, a descent, and exact Heegner points over the ring class field
(as at 11a1, `D = −7`). The last is V9's Route A:
- the Rankin–Selberg derivative (T002) and holomorphic projection (T001), the analytic half;
- Néron local heights on `E` (A11);
- the finite local symbols (A13) and the archimedean identity (A14), the hardest piece.

**First instances.**

- **`37b1 ⊗ χ₋₁₃₉`.** Smallest conductor, and `h(−139) = 3`. Modularity, the period bridge and Heegner points of
  37b1 are in Lean (T011). `X₀(37)` has genus two; V9 §1 item 4 discusses the degree-two map.
- **`17a1 ⊗ χ₋₁₁₃₁` and `11a1 ⊗ χ₋₈₂₄`.** Genus one: `X₀(N) = E`, so heights are taken on `E` itself. The
  Heegner systems of 11a1 and 17a1 are unconditional in Lean. Here `h = 8` and `h = 20`.
- **5077a1.** Also needs modularity at level 5077 (`docs/RANK-TWO.md`, N2).
