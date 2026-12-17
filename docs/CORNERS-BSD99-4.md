# Strong BSD for `E₉₉`, round four: `√−3` in the ring class field, and the rational 5-isogeny

`E₉₉ : y² − 3y = x³ + 3x² − 9` (`Twists.Twist99.curve99`) is `11a3 ⊗ χ₋₃`. Round three reduced
the strong BSD formula for `E₉₉` to two inputs (`Assembly99.strongBSD_E99_of_heegnerPoints`):

- a Heegner system over `K = ℚ(√−2)` at each prime `p ∉ {2, 5}`, with base point `k · y_K`
  for some `k ∣ 5`;
- `Ш(E₉₉/ℚ)[5] = 0`.

This round set four targets. Their status:

| Target | Status |
|---|---|
| 1. `√−3 ∈ K[3]`, and `√−3 ∉ K[f]` for `3 ∤ f` | proved (`SqrtNegThree.lean`) |
| 2. The base case `f = 3` of the Heegner system | not started; §4 gives the reasons |
| 3. `Ш(E₉₉)[5] = 0` by the 5-isogeny | partly done: the isogeny over `ℚ`, its degree, and the reduction of `Ш[5] = 0` to two isogeny Selmer groups are proved (`FiveIsogeny99.lean`); the vanishing of those Selmer groups is not formalised (§3) |
| 4. Unconditional `StrongBSD E₉₉` | not reached; the sharpest conditional is in §5 |

The new files are in `tau-track/TauTrack/Corners/BSD99/`. There is no `sorry`, `axiom` or
`native_decide` in them. `#print axioms` on the eleven headline theorems listed below gives
`propext`, `Classical.choice` and `Quot.sound`, or a subset of these. The only named hypothesis
is the Selmer bound of §5. It is a statement about two finite groups of Galois cohomology
classes, it does not mention `Ш`, and its doc comment records the classical argument.

## 1. The `private` edit to `Heegner/MainTheoremCM.lean`

Commit `e0b6676f` removes `private` from two declarations in namespace
`TauTrack.Heegner.MainTheoremCM`, and changes nothing else:

- `intermediateField_le_of_frobeniusPrimeSet_one_subset`, Bauer's theorem. If almost every
  prime of `K` that splits completely in `E₁` also splits completely in `E₂`, then `E₂ ≤ E₁`.
- `numberField_of_finiteDimensional`, which is mentioned in the binders of the hypothesis
  `hsub` of the first declaration.

Each module was rebuilt in its own call, under `MemoryMax=6G`. There was no name clash.

| Module | Time | Peak |
|---|---|---|
| `Heegner.MainTheoremCM` | 18 s | 1.11 GB |
| `HeegnerBridge.CMValues` (importer) | 4 s | 0.65 GB |
| `Heegner.Level11HeegnerSystem` (importer) | 47 s | 2.10 GB |

## 2. Target 1: `√−3` and the ring class fields of `ℚ(√−2)`

### `SqrtNegThree.lean`

`K = Kneg2 = ℚ(√−2)`, and `K[f] = ringClassFieldOf K f` is the ring class field of the order
`ℤ + f𝒪_K`.

- `fieldSqrtNegThree_le_ringClassFieldOf_three`: **`K(√−3) ≤ K[3]`**, inside a separable closure
  of `K`. The proof uses Bauer's theorem with the exceptional set
  `{𝔭 ∣ 12} ∪ (ramified primes of K[3]/K)`. A prime `𝔭 ∤ 12` that splits completely in `K[3]`
  has trivial class in `Pic(ℤ + 3𝒪_K)`. So `𝔭 = (β)` with `β ∈ ℤ + 3𝒪_K`, and
  `N𝔭 = A² + 18n²` with `3 ∤ A`. Hence `N𝔭 ≡ 1 (mod 3)`, so `−3` is a square in the residue
  field, and `𝔭` splits in `K(√−3)` (`mem_frobeniusPrimeSet_fieldSqrtNegThree`).
- `exists_sq_eq_neg_three_mem_ringClassFieldOf_three`: **`∃ r ∈ K[3], r² = −3`**.
- `sq_ne_neg_three_of_mem_ringClassFieldOf`: **for `3 ∤ f`, no `r ∈ K[f]` has `r² = −3`**. The
  prime `𝔭₃ = (1 + √−2)` above 3 is unramified in `K[f]` when `3 ∤ f`
  (`isUnramifiedAt_ringClassFieldOf`). But `(3) = 𝔭₃ · 𝔭₃'` with `𝔭₃' ⊄ 𝔭₃`, so a square root
  of `−3` would give a prime `Q ∣ 𝔭₃` with `Q² ∣ (3)` in `𝒪_{K[f]}`, a contradiction.

The inertia-degree hypothesis anticipated in the brief is not needed. A residue field of order
`q ≡ 1 (mod 3)` already contains a square root of `−3`
(`exists_sq_eq_neg_three_of_three_dvd_card_sub_one`).

These two facts give half of the field identity `K[3f] = K[f](√−3)` for `3 ∤ f`, which the
twisted Heegner design (`TwistedDescent99.smul_twist_sub`) uses. They give
`K[f](√−3) ≤ K[3f]`, and they show that `√−3 ∉ K[f]`. The reverse inclusion needs
`[K[3f] : K[f]] = 2` for the split prime 3 (`χ_K(3) = 1`). The corpus has the step-degree
formula only for inert primes (`Kolyvagin.RingClassTower.finrank_ringClassFieldOf_mul_unitIndex`,
hypothesis `hinert`). The split case is open.

## 3. Target 3: the rational 5-isogeny of `E₉₉`

### Construction sheet

`scripts/numerics/bsd99_five_isogeny_check.py` uses cypari2 and makes exact assertions only.

1. `E₉₉`: conductor 99, `Δ = −3⁶ · 11`, `j = −4096/11`, trivial torsion; `I₀*` at 3 with
   `c₃ = 1`, `I₁` at 11 with `c₁₁ = 1`.
2. `x(x + 3)` divides `ψ₅`. Over `F = ℚ(√−3)`, `P = (0, (3 + 3√−3)/2)` has order 5,
   `2P = ±(−3, (3 + 3√−3)/2)`, and `τP = −P`. So `ker φ = ℤ/5 ⊗ χ₋₃`.
3. Vélu's quotient is `E′ = ⟨0, 3, −3, −90, 531⟩`. It has conductor 99 and trivial torsion, and
   it is the twist of 11a1 by `−3`. The isogeny class is a chain of 5-isogenies, with matrix
   `[1, 5, 25; 5, 1, 5; 25, 5, 1]`.
4. `χ₋₃(5) = χ₋₃(11) = −1`.
5. `F` has class number 1 and unit group `μ₆`. 3 ramifies in `F`, and 5 and 11 are inert.
   `τ(√−3)/√−3 = −1`.

The script prints, without asserting, that `L(E₉₉, 1)/Ω = 1`. A separate exploratory
computation gave `Ω(E′) = Ω(E₉₉)` and all Tamagawa numbers of `E′` equal to 1, again without
assertion.

### `FiveIsogeny99.lean`

- `twist_curve11a2`: `curve11a2.quadraticTwistOf 1 1 = curve99'`, where
  `curve99' = ⟨0, 3, −3, −90, 531⟩`. Also `Δ_curve99'_eq : Δ(E′) = −3⁶ · 11⁵`.
- `equation_veluX99_veluY99`: `X′ = N(x)/D(x)²` and `Y′ = (y·A(x) + B(x))/D(x)³` satisfy the
  equation of `E′` in the function field of `E₉₉`. Here
  - `D = x² + 3x`,
  - `N = x⁵ + 6x⁴ + 27x³ − 162x − 243`,
  - `A = x⁶ + 9x⁵ + 9x⁴ + 81x³ + 486x² + 1458x + 1458`,
  - `B = 27x⁴ − 81x³ − 729x² − 2187x − 2187`.

  Cleared of denominators, the identity is a `linear_combination` with cofactor `A(x)²`.
- `isogeny99 : Isogeny E₉₉ E′` over `ℚ`. It sends infinity to infinity because `X′` has a
  double pole there.
- `degree_isogeny99`: **`deg φ = 5`**. TauCeti's `degree_eq_natDegree_num_xRatFunc` says the
  degree is that of the numerator of `x ∘ φ` in lowest terms. `N` is prime to `D²`, by the
  Bézout relation `(x³ + 3x² + 18x − 54)·D − N = 243`. The general step is
  `natDegree_num_div_of_isCoprime`.
- `card_point_E99`: `E₉₉(ℚ) = 0`, from rank 0 (`Descent99.finrank_point_E99`) and trivial
  torsion (`card_torsion_E99`).
- `card_selmerGroup_five_E99`: `#Sel₅(E₉₉) = #Ш(E₉₉)[5]`.
- `card_selmerGroup_five_E99_le`: **`#Sel₅(E₉₉) ≤ #Sel^φ(E₉₉) · #Sel^φ̂(E′)`**. This comes from
  `Szpiro.ShaFive.card_selmerGroup_degree_le`, using TauCeti's dual isogeny.
- `torsionBy_sha_five_E99_of_card_selmerGroup`: **`Ш(E₉₉)[5] = 0` as soon as
  `#Sel^φ(E₉₉) · #Sel^φ̂(E′) ≤ 1`**.

This builds part (P1) of the T013 plan for this one curve: an isogeny over `ℚ` with a
Galois-stable, non-rational kernel. It does not use Galois descent. The isogeny is written down
over `ℚ` directly, and its degree is read from the `x`-coordinate.

### The descent that is not formalised

Both Selmer groups vanish. This is the classical isogeny descent of Cassels (*J. reine angew.
Math.* 217, 1965), Schaefer–Stoll (*Trans. AMS* 356, 2004) and Silverman X.4. Let
`M = ℤ/5(χ₋₃)` and `F = ℚ(√−3)`.

- **`Sel^φ̂(E′) = 0`.** By the Weil pairing, `E′[φ̂] ≅ μ₅ ⊗ χ₋₃`. Restriction to `F` is
  injective on 5-primary classes, since `[F : ℚ] = 2`. It identifies `H¹(ℚ, μ₅ ⊗ χ₋₃)` with the
  classes `a ∈ F^×/F^×⁵` such that `τ(a)·a` is a fifth power. A Selmer class is unramified
  outside `{3, 5, 11}`. As `h(F) = 1`, it lies in `⟨√−3, 5, 11⟩ · μ₆` modulo fifth powers.
  `μ₆` is 5-divisible, and `τ` fixes each generator up to `−1 = (−1)⁵`. So `τ` acts trivially on
  this group, and `τ(a)·a = a²` is a fifth power only when `a` is.
- **`Sel^φ(E₉₉) = 0`.** The local conditions are as follows.
  - `H¹(ℚ₃, M) = 0`: `H⁰ = 0`, and `H² = H⁰(ℚ₃, μ₅ ⊗ χ₋₃)^∨ = 0` because `χ₋₃` is ramified at
    3.
  - At 11 the image is zero. `E₉₉(ℚ₁₁)[φ] = 0`, the Tamagawa numbers are 1 on both sides, and
    `H¹_ur(ℚ₁₁, M) = M/(Frob − 1)M = 0`.
  - At 5, `φ` has étale kernel and good ordinary reduction, so the image is
    `H¹_ur(ℚ₅, M) = 0`.
  - `H¹(ℝ, M) = 0`.

  Restricted to `F`, a Selmer class is a homomorphism `G_F → ℤ/5` unramified at every finite
  place. Since `h(F) = 1`, it is zero.
- **Consistency.** The Cassels ratio `#Sel^φ / #Sel^φ̂` equals 1. Both rational kernels are
  trivial, `Ω(E′) = Ω(E₉₉)`, and every Tamagawa number is 1.

Formalising this needs four things the corpus does not have:

- **(P2) twisted Kummer theory.** This is the identification of `H¹(ℚ, μ₅ ⊗ χ)` and
  `H¹(ℚ, ℤ/5 ⊗ χ)` with eigenspaces over `F`, through TauCeti's isogeny Selmer groups.
  `TwistFamily.Descent.card_selmerGroup_le_card_selmerGroup_baseChange` gives restriction from
  `ℚ` to a quadratic field only for the full `p`-Selmer group, not for isogeny Selmer groups.
  Note that for `F = ℚ(√−3)` the full `Sel₅(E₉₉/F)` is `Sel₅(11a3/F)`, which contains
  `Sel₅(E₉₉/ℚ)` again, so that route does not reduce the problem.
- **The `S`-unit computation in `F`.** Mathlib's `IsDedekindDomain.selmerGroup` (`K⟨S, n⟩`) is
  the natural target, with its `fromUnit` map.
- **Local conditions** at 3, 5, 11 and `∞` for these twisted modules. The `ShaThree37b` and
  1.293 patterns cover rational kernels only.
- **Non-existence of unramified quintic extensions of `F`.** Mathlib's Minkowski discriminant
  bound would do it without class field theory. An unramified `L/F` of degree 5 would have
  `|d_L| = 3⁵ = 243`, while `(4/9)(3π/4)^{10} > 2000`. This route needs the tower formula for
  discriminants, which was not found.

T013 estimates this at about 2,000 lines. It was not attempted this round.

## 4. Target 2: the base case `f = 3`

The base point of the twisted design is `y′_∅ = Ψ(x₃ − g x₃)`. Here `x₃` is a level-11 CM
point of conductor 3 over `K`, `g` generates `Gal(K[3]/K)`, and `Ψ : 11a3 ≅ E₉₉` is the
twist over `F`. Numerically `y′_∅ = ±5 · y_K` (`HeegnerPoint99.lean`), which
`Assembly99.strongBSD_E99_of_heegnerPoints` already accepts through `k ∣ 5`. Neither route
from the brief was started, for these reasons.

- **`x₃` is not defined in the corpus.** `Heegner.Level11HeegnerSystem.yHeegner` requires
  `hf13 : 13 ≤ f` (line 811). Its analytic nonvanishing estimate is proved only for `f ≥ 13`.
  The conductor-3 points therefore have no definition to build on. The relations at conductor
  `3f` (item M5 of round three) are also open.
- **Route (a), exact CM values at discriminant `−72`.** The class polynomial
  `x² − 377674768000x + 232381513792000000` does not occur in TauTrack or TauCeti (grep of
  both coefficients, 17 Dec 2026). The corpus computes CM values only for class number one
  (`HeegnerBridge.CMValues`). Class number two needs the two conjugate values in `K(√−3)` and
  their images on `X₀(11)`.
- **Route (b), heights.** The corpus has canonical heights and naive-height comparisons
  (`Index11.HeightBound*`, used by `MinusPart99`). It has no analytic bound for the modular
  parametrisation of 11a3 at a CM point of discriminant `−72`, and without one `p ∤ m` cannot be
  bounded.
- **The field identity `K[3f] = K[f](√−3)`.** It is half supplied by §2. The other half needs
  the split-prime degree formula.

## 5. Target 4: the sharpest conditional

`FiveIsogeny99.strongBSD_E99_of_heegnerPoints_of_selmer` has these hypotheses:

- `pts`: a `RingClassHeegnerPoints` system for `E₉₉` over `ℚ(√−2)` at each prime `p ∉ {2, 5}`,
  with base point `k · y_K` and `k ∣ 5`. This is unchanged from round three.
- `hsel : #Sel^φ(E₉₉) · #Sel^φ̂(E′) ≤ 1`, for `φ = isogeny99`. It replaces the hypothesis
  `Ш(E₉₉)[5] = 0`. The hypothesis is true by §3, and its doc comment cites Cassels,
  Schaefer–Stoll and Silverman X.4.

From these it concludes `FormalConjectures.StrongBSD E99.toAffine`. The unconditional
statement was not reached. Two things stop it: the Heegner systems, which need targets 2 and M5,
and `hsel`, which needs (P2) and the local analysis of §3.

## 6. Searches behind the absence claims (17 Dec 2026)

- **octo** (`octo search query --scope all`) was run on five queries: "Selmer group of an
  isogeny whose kernel is a quadratic twist of Z/p"; "Selmer group injects under restriction to
  a quadratic extension for odd p"; "canonical height Neron-Tate height of a point"; "Hilbert
  class polynomial of discriminant with class number two"; "Kummer map image unramified outside
  S units modulo p-th powers number field". The top hits were Mathlib's
  `IsDedekindDomain.selmerGroup`, its `fromUnit` and `valuation_ker_eq`, Mathlib's `naiveHeight`
  and Northcott instance, and the modular discriminant. None of them is a twisted isogeny
  descent, a Selmer restriction for isogenies, or a class polynomial.
- **grep in TauCeti and TauTrack:**
  - the class polynomial coefficients: none;
  - `canonicalHeight|neronTate`: TauTrack only (`Index11/HeightBound*`, `MinusPart99`,
    `BSDBridge`, `RankLattice`, `PrimeLevel/TightSaturation`), with no bound at CM points;
  - Selmer restriction theorems: `TwistFamily/Descent.lean:289` (full `p`-Selmer only) and
    TauCeti's `selmerGroup_eq_comap_restrictedKerLocalization`;
  - "twisted kernel": TauCeti hits only in symplectic geometry and `Isogeny/Frobenius`;
  - `hf13`: `Heegner/Level11HeegnerSystem.lean:811` and `:880`.
- **Ring class degrees** (`Kolyvagin/RingClassTower.lean`): the step formulas at lines 590, 650
  and 682 all assume `hinert`.
- **Infrastructure used and found** (TauCeti): `Isogeny.XRatFunc` (`degree_eq_natDegree_num_xRatFunc`,
  `eq_xRatFunc_iff`), `Isogeny.Dual` (`dual`, `degree_dual`, `isSeparable_dual_and_self_iff`),
  `Selmer/Isogeny/Finite` (`finite_selmerGroup_place`), and the Vélu, descent and Galois files
  `Velu/Descent`, `Isogeny/Descent` and `Isogeny/Galois`. The last three were read but not
  needed.

## 7. Builds and memory

Every build was one module per call, under `systemd-run --user --scope -p MemoryMax=6G
-p MemorySwapMax=0` with `LEAN_NUM_THREADS=2`.

| Module | Result | Time | Peak |
|---|---|---|---|
| `Corners.BSD99.SqrtNegThree` (final) | OK, no warnings in file | 10 s (re-check 5 s) | 1.06 GB |
| `Corners.BSD99.SqrtNegThree` (first, failing) | errors fixed | | 2.0 GB |
| `Corners.BSD99.FiveIsogeny99` (first, failing) | 2 errors, fixed | 97 s | 2.80 GB |
| `Corners.BSD99.FiveIsogeny99` (final) | OK, no warnings in file | 10 s | 1.09 GB |

The peak for the round is 2.80 GB. Python ran under `MemoryMax=4G`.

`#print axioms` was run on the eleven headline theorems:

- `fieldSqrtNegThree_le_ringClassFieldOf_three`
- `exists_sq_eq_neg_three_mem_ringClassFieldOf_three`
- `sq_ne_neg_three_of_mem_ringClassFieldOf`
- `twist_curve11a2` (`propext` only)
- `equation_veluX99_veluY99`
- `isogeny99`
- `degree_isogeny99`
- `card_selmerGroup_five_E99`
- `card_selmerGroup_five_E99_le`
- `torsionBy_sha_five_E99_of_card_selmerGroup`
- `strongBSD_E99_of_heegnerPoints_of_selmer`

Each gives a subset of `propext`, `Classical.choice` and `Quot.sound`.

## 8. Commits on `lane/bsd99-4`

- `e0b6676f`: `private` removed from two declarations of `MainTheoremCM` (§1).
- `1a9b0867`: `SqrtNegThree.lean` (§2).
- `1806f3b8`: `scripts/numerics/bsd99_five_isogeny_check.py` (§3).
- `39d21a9b`: `FiveIsogeny99.lean` (§3, §5).
- This report.
