# Scaling up: the base, the cost of the next curve, and the general theorems that remove it

Inventory of 15 Dec 2026, after round 3 (STRUCTURES 1.286–1.288), updated after round 4 (task T010, 1.293). It continues
`docs/DEEP-RUN-PLAN-PART-2.md` §9, which recorded the state of 14 Dec. Names were checked against
`deep/2026-12-14-part2` at `449b05d`. Each absence below is from a `grep -rn` over `tau-track/TauTrack`, the Tau Ceti
tree and Mathlib at the pins of that date, with the pattern given.

## 1. The base

**Curves.**
- **Strong BSD, no hypotheses:** 11a1, 11a2, 11a3, 17a1, 19a1 (1.278, 1.280, 1.284, 1.288). T010 added 17a2,
  17a3, 17a4, 19a2 and 19a3 (1.293), which completes the ten curves of conductor 11, 17 and 19.
- **Weak BSD:** 27a3, 32a2, 37a1, 288a1, 389a1 (1.278).
- **Tunnell's central value formula:** every squarefree `n` (1.285).

**The chain from a curve to `StrongBSD`, and what is general in it.**

| Step | General theorem | Where | Restriction |
|---|---|---|---|
| Heegner system | `ringClassHeegnerPointsOfBridge`, `ringClassHeegnerPointsOfBase` | 1.273–1.279, 1.287 | needs a `ModularBridge N W` |
| Kolyvagin over `K` and over `ℚ` | `kolyvagin_rank_and_sha_over_K_of_vanishing`, `kolyvagin_over_rat_of_sign_neg_one_of_vanishing` | 1.289 (from `Kolyvagin/Main.lean`) | inputs (h2), the local condition, (h5) below |
| (h2) large image | `LargeImage/` (semistable, odd `p`); `galRep_surjective_of_prime_power_disc` | 1.286 | semistable |
| Local condition at bad places | `descentClassesVanishAt_of_splitMultiplicative_of_tamagawa`, `descentClassesVanishAt_forall_of_prime_power_disc` | 1.289 | split multiplicative, `p ∤ c_w` (earlier: `E(K_w)[p] = 0`, 1.286) |
| Local condition above `p` | `Unramified/`, `descentClassesVanishAt_of_splitNode` | 1.264, 1.266, 1.286 | good or split multiplicative |
| `Ш = 0` from all `Ш[p] = 0` | `isAddTorsion_H1`, `eq_bot_of_torsionBy_prime_eq_bot` | 1.267 | none |
| `L(E, 1)/Ω` | `FrickeRelation.exists_int_mul_L_one_eq`, `mul_L_one_eq_of_bounds` | 1.290 (after 1.286) | a `PeriodBridge N W`: any level, poles in `ℍ` allowed |
| Manin's relation at level `N` | `manin_relation`, `manin_mem_periodLattice` | `Manin/LevelN.lean` | none |
| BSD quotient in rank 0 | `birchSwinnertonDyer_iff_of_rank_zero` | 1.286 | none |
| Vocabulary of formal-conjectures | `strongBSD_iff_birchSwinnertonDyer_and_finite_sha`, `tateShafarevichEquivSha` | 1.278 | none |
| Along isogenies | `strongBSD_iff_of_isogeny`, `sha_eq_bot_of_card_selmerGroup_eq_index`; TauCeti's master identity and Cassels' product formula; `birchSwinnertonDyer_iff_of_isogeny_of_rank_zero`, `mem_selmerGroup_twoIsogeny_iff`, `selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny` | 1.280, 1.293, TauCeti | rank 0; the `bsdQuotient` equality reduces to one finite identity of periods, Tamagawa numbers and torsion (1.293) |
| Assembly | `strongBSD_of_prime_level_heegner_tamagawa` | 1.289 (after 1.288) | `|Δ| = N^m`, split reduction at `N` |

## 2. What the next curve costs

Take a rational newform of prime level `N` with `L(f, 1) ≠ 0`. Below 115 these are `N` = 11, 17, 19, 37 (37b), 67, 73,
89 (89b), 109 and 113 (PARI, `mfsplit`, 15 Dec 2026). From 37 on, `X₀(N)` has genus at least 2. For such an `N` the
inputs of `strongBSD_of_prime_level_heegner` are:

| Input | Today | Kind of work |
|---|---|---|
| Modularity, continuation | theta series and Honda parametrisation (`HondaParam`), per level: done at 11, 17, 19, 32, 37a, 37b, 43, 53, 61, 389; not yet at 67, 73, 89, 109, 113 | certificate per level |
| `ModularBridge N W` / `PeriodBridge N W` | `ModularBridge` at genus one (1.279); `PeriodBridge` at 37 (1.292) | **Heegner side missing beyond genus one** |
| Fricke relation, `T₀ = φ(0)` | genus one | follows from the bridge |
| Heegner point `y_K` and `y_K ∉ pE(K)` | exact over a class-number-one `K`, then a twist sieve (1.287) | certificate per curve |
| Local condition at `N` | `p ∤ c_N` (1.289) | done for `|Δ| = N^m` |
| `Ш[p]` at `p ∣ 2m` | general descents (1.293) | 2-isogeny and odd prime-degree descents over `ℚ` |
| `L(E, 1)/Ω` | from any `PeriodBridge` (1.290) | done once the bridge exists |
| Torsion, Tamagawa numbers, minimality | finite computations by `decide` | certificate |
| The sign of `Δ` | `|Δ| = N^m` (1.289) | done |

The missing item in bold, the bridge beyond genus one, is what separates the base from the next six curves. Two more, the local condition at `N` and `L(E, 1)/Ω`, were removed on 15 Dec 2026 by S4 (1.289) and S2 (1.290). Their finite data already
has the shape the assembly theorem asks for (PARI, 15 Dec 2026):

| curve | `[a₁, a₂, a₃, a₄, a₆]` | `Δ` | `#E(ℚ)_tors = c_N = m` | `a₂` | class-number-one `K` with `N` split | `p ∣ N − 1`, `p ∤ 2m` |
|---|---|---|---|---|---|---|
| 37b1 | `[0, 1, 1, −23, −50]` | `37³` | 3 | 0 | `−7, −11, −67` | none |
| 67a1 | `[0, 1, 1, −12, −21]` | `−67` | 1 | 2 | `−7, −8, −11, −43` | 3, 11 |
| 73a1 | `[1, −1, 0, 4, −3]` | `−73²` | 2 | 1 | `−8, −19, −67` | 3 |
| 89b1 | `[1, 1, 0, 4, 5]` | `−89²` | 2 | 1 | `−8, −11, −67` | 11 |
| 109a1 | `[1, −1, 0, −8, −7]` | `−109` | 1 | 1 | `−7, −43` | 3 |
| 113a1 | `[1, 1, 1, 3, −4]` | `−113²` | 2 | −1 | `−7, −8, −11, −163` | 7 |

In each row, `L(E, 1)/Ω = 1/m` if `Ш = 0`, and `a₂ ≢ 3 (mod p)` for every `p ∤ 2m`. The levels 73, 89 and 113 are
of the Neumann–Setzer form `N = u² + 64`, and these three curves have a rational point of order 2. The last column lists the primes at which the earlier
(h3) failed; S4 removed that condition (1.289), and all six curves have split reduction at `N` with `c₄` prime to `Δ`.

## 3. The general theorems that remove those costs

Ranked by how many items each removes.

**S1. The modular parametrisation at every level.** From `f`, its Eichler integral `z(τ) = 2πi∫_{i∞}^τ f`, the
period lattice `Λ_f` (`Manin/LevelN.lean`) and the Weierstrass function: `x = ℘_{Λ_f}(z)`, `y` from `℘′`. Mathlib has
`PeriodPair.weierstrassP` with `derivWeierstrassP_sq`: `℘′² = 4℘³ − g₂℘ − g₃`. Two points need care:
- **Identifying `Λ_f` with the lattice of `E`.** This is optimality and the Manin constant. For a given curve it can
  be done by a certificate instead: write `x` and `y` as quotients of modular forms of level `N`, and check the
  Weierstrass equation by Sturm's bound, as T008 did for `u₁₉` and `u₁₇`.
- **`ModularBridge.equation` holds for every `τ ∈ ℍ`.** That is right exactly when every preimage of `O` is a cusp:
  true at genus one, and at 37a1, where `φ(0) = O`. In general `x` has poles inside `ℍ`, so a general bridge needs a
  variant that holds off a discrete set. The shared structure is not to be changed: add a second structure with a
  map into the Heegner construction.

This removes the genus restriction from the Heegner system, the Fricke relation and `T₀`.

After S2 (1.290) the target is sharper. `PeriodBridge.ofLattice` builds the bridge from the single inclusion
`2πi·Λ_f ⊆ Λ_W`, and `ofFrickeEigen` adds the Fricke relation once `exp_W(L(f, 1)) = T₀`. At 37b1 the inclusion
comes from `x = G/F` on `{F ≠ 0, f ≠ 0}`, `rel37b` and the uniqueness argument of `pointC_eq_expCurve`; `T₀` comes
from Manin at `p = 2` and `E(ℝ)[3] = {O, ±(8, 18)}`. What remains after that is a Heegner system from a
`PeriodBridge`: the Heegner construction (1.273–1.279) reads the coordinates of a `ModularBridge`.

**Done at 37, 15 Dec 2026 (1.292):** `bridge37b`, `fricke37b` with `T₀ = (8, 18)`, `L(37b1, 1) = Ω/3`, and
`strongBSD_curve37b1_of_heegner`, which needs only `Ш[2] = Ш[3] = 0` and a Heegner system.

**The Heegner side beyond genus one (done 15 Dec 2026, T011, 1.297, by route (d) below; the design is kept for the record).** The fibre of `φ` over `O` is `{∞, P}`, where `P` is the
rational non-cuspidal point with `j(P) = j₀ = −7·137³·2083³`, so every function pulled back from 37b1 has poles in
`ℍ` and no `ModularBridge` exists. The proposed structure is a bridge with denominator: `x = A/(j − j₀)²`,
`y = C/(j − j₀)³` with `A, C` holomorphic on `ℍ` (`IsGamma0Fn 37 ℚ`), the weighted Weierstrass equation, and
`pointC := bridge37b.param`. Heegner values divide by `j(c) − j₀`, which is nonzero because `j₀` is not a CM value.
The Heegner point over `ℚ(√−7)` is known exactly: `y_K = ((−27 − √−7)/8, (−31 + 3√−7)/16)`, `y_K + ȳ_K = T₀`.
The agent's estimate is 4,500–5,500 lines in six layers (structure ~850; `IsGamma0Fn` for `A`, `C` by Sturm
certificates ~1,100; exact `y_K` ~900; Hecke relation ~250; Frobenius congruence 1,000–1,500; saturation ~450).

The hard layer is the Frobenius congruence at Kolyvagin primes `ℓ`. Heegner points reduce to supersingular points
modulo `ℓ` (Deuring), so where `j₀` is ordinary modulo `ℓ`, `j(c) − j₀` is a unit and the existing coordinate
argument applies. But `j₀` is supersingular at infinitely many `ℓ` (Elkies; for example `ℓ = 137`), a set of density
zero (Serre). Routes:
- (a) a reduction lemma in weighted coordinates covering `A ≡ C ≡ j − j₀ ≡ 0`, which needs the local geometry of
  `X₀(37)` modulo `ℓ`;
- (b) a Kolyvagin argument that excludes a set of primes of density zero, which changes `Kolyvagin/Main.lean` and
  needs Chebotarev with density;
- (c) Kolyvagin primes with an extra Chebotarev condition: `Φ₂(j₀, Y)` irreducible modulo `ℓ` (density 1/3).
  Then `j(c) ≢ j₀` modulo every `w | ℓ`, without supersingular reduction: for `𝔭 | 2` in `K = ℚ(√−7)`,
  `j(𝔭 ⋆ c) ∈ K[f]` is a root of `Φ₂(j(c), Y)`, the residue field at `w` is `𝔽_{ℓ²}`, and an irreducible cubic over
  `𝔽_ℓ` has no root there. The splitting field of `Φ₂(j₀, Y)` is `ℚ(E₀[2])` for `j(E₀) = j₀`, an `S₃` field over
  `ℚ(√−5)`, so it is disjoint from the Kolyvagin field. Checked in PARI (`scripts/heegner_37b1_phi2_check.py`).
  This is the route T011 recommended (written 15 Dec 2026).
- (d) **Done (T011, 1.297): two charts that the Fricke involution separates.** With `t = (η(τ)/η(37τ))²`,
  `t·(t ∘ w₃₇) = 37` and the denominator `d = t + 1` (`t(P) = −1`), the identity `(t ∘ w₃₇)·d − d ∘ w₃₇ = 36` holds on
  `ℍ`. So at every CM point `c` and every prime `w ∤ 6·(denominators)`, `d(c)` or `d(w₃₇c)` is a `w`-unit. The
  first chart reads `φ(c)`, and the second reads `φ(c) = ε·φ(w₃₇c) + T₀` through the Fricke relation. The
  excluded set of primes stays finite, so `Kolyvagin/` is used unchanged, and no density argument is needed.
  The construction needs only that `w_N` move the non-cuspidal poles off themselves: at 73a1 it does
  (`φ(w₇₃P) = T₀ ≠ O`); at 67a1 it does not, since the pole `P₋₆₇` is a CM point fixed by `w₆₇` (Gemini's PARI notes
  in `tasks/done/T011-heegner-beyond-genus-one-37b1.md`).
- (e) **Proposed (1.300, task T014): Hecke charts.** Where `w_N` does not move the poles (`T₀ = O`: 67a1, 109a1), use
  `Σ_A φ(A·c) = a_ℓ·φ(c)` over the `ℓ + 1` Hecke neighbours (`PeriodBridge.sum_param_primitiveReps_of_heckeT`, proved in
  T011). A Bézout identity between `D(j)` and its norm `Res_Y(Φ_ℓ(j, Y), D(Y))` along `T_ℓ` separates the zeros of `d`
  from their `ℓ`-neighbours, and (S3) then holds after multiplication by `a_ℓ`, which is enough modulo `p ∤ a_ℓ`.
  `ℓ = 2` separates the CM pole at 67 (`Φ₂(j₋₆₇, j₋₆₇) ≠ 0`), and `a₂ = 2` at 67a1, `a₂ = 1` at 109a1.

**S2. `L(E, 1)/Ω` at every prime level with Fricke sign `−1`.** Done 15 Dec 2026 (1.290), for the new structure
`PeriodBridge N W`, with `k` fixed by two-sided bounds (`k = 2` in the `ω` form at 37b1). 1.286's proof uses the bridge at the Fricke fixed
point `i/√N` and the order of `T₀`. Its hypotheses are genus-one data only because the bridge was. Restated for
`ModularBridge N W` and `FrickeRelation (−1)`, with `manin_mem_periodLattice` for rationality, it gives
`L(E, 1)/Ω = k/n` with `k` prime to `n`, and a crude bound fixes `k`.

**S3. The primes dividing `2m`.** Done 15 Dec 2026 (T010, 1.293): a 2-isogeny descent, an odd prime-degree descent for kernels
`ℤ/p` and `μ_p`, and transfer along isogenies. The odd primes dividing `m` are those at which `E` has a rational
point of order `p`, so `E[p]` is reducible and Kolyvagin's argument does not apply. The descent along the
`p`-isogeny that this point defines is the general tool. At the genus-one levels `m = num((N − 1)/12)`, the order
of Mazur's Eisenstein ideal (1977, recalled).

**S4. (h3) as Kolyvagin states it.** Done 15 Dec 2026 (1.289), at split multiplicative places in every residue
characteristic. The corpus asked for `E(K_w)[p] = 0` at bad `w`. Classically the condition at a
bad place is on the Tamagawa number (Gross, *Kolyvagin's work on modular elliptic curves*, recalled): `p ∤ c_w`.
At a split multiplicative place this is a statement about `ℚ_N^× / q^ℤ` and the unramified classes. It is the same
kind of argument as `Unramified/` at good places (1.264). This removes the condition `p ∤ N − 1`, which fails at five of the six curves of §2: at 67 for `p = 3, 11`, at 73
for 3, at 89 for 11, at 109 for 3, and at 113 for 7.

**S5. Isogeny invariance of BSD (Cassels 1965).** TauCeti reduces it to two statements:
`bsdQuotient_eq_of_card_selmerGroup_and_card_range_shaMap`, the global Selmer ratio formula and
`#φ(Ш(E₁)) = #φ̂(Ш(E₂))`. It proves the inequality half of the first:
`relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le`, the orthogonality given by reciprocity. Missing:
- equality, which is Poitou–Tate exactness for the isogeny Selmer groups;
- the image equality, through the Cassels–Tate pairing.

With both, BSD for one curve gives it for the whole isogeny class with no further computation. T010 did the classes
of 17 and 19 edge by edge (1.293). Size: large, infrastructure.

Tau Ceti is building the equality upstream, after our pin of 1 Dec 2026 (`gh api`, 15 Dec 2026, commits touching
`EllipticCurve/GaloisCohomology/Selmer/Isogeny/`): the global duality pairing on restricted products of local isogeny
cohomology (5 Dec), discreteness of the global localisation images (5 Dec), and continuous characters and double
annihilators for the global isogeny Tate pairing (14 Dec). So S5 is not a task for us now: when the Selmer ratio
formula lands upstream, bump the pin (on a branch, measuring breakage) and rederive 1.293's class theorems from it.

**S6. The Heegner point beyond class number one.** Two routes:
- **Certificate, per curve.** The imaginary quadratic fields of class number one, apart from discriminants −3 and
  −4 (which the corpus excludes), have discriminants `−7, −8, −11, −19, −43, −67, −163`. `N` must split in one of
  them, as it does for every curve of §2. Then an exact `y_K` and a twist sieve, as in 1.287.
- **Gross–Zagier.** The derivative of `rsLambda` at 1, holomorphic projection, and heights (§9.4 of the plan). Not
  started: `grep -rnE 'deriv_rsLambda|hasDerivAt_rsLambda'` finds nothing. This route is needed for rank one in any
  case.

**S7. Reduction beyond split multiplicative.** Non-split multiplicative and additive places: the local condition, the
large image (CM curves have a non-surjective image) and the Tamagawa numbers. `grep -rnE 'IsAdditive|nonsplit'` over
`Unramified/` and `Kolyvagin/` finds nothing. Needed for composite levels and for the CM curves `E_n` of Tunnell's
problem.

**S8. Modularity for a given curve.** Today each level gets a theta-series parametrisation. The Faltings–Serre–Livné
method decides `ρ_E ≅ ρ_f` from traces at a finite, explicit set of primes, given that `f` exists. With `f` built
from modular symbols or eta and theta products, modularity of a given curve becomes a certificate. Modularity for
every `E/ℚ` stays out of reach.

## 4. Twist families: the strand that scales along a family instead of along levels

Three general pieces now act on the quadratic twists `E^D` of one curve:

1. **The sign.** Birch's twisting lemma at level `N` (1.285, `FrickeLevel.normalizedFricke_twistForm`). If
   `f|W_N = c₀f` and `ψ` is primitive quadratic of conductor `r` prime to `N`, then `f ⊗ ψ` is an eigenform of
   `W_{Nr²}` with eigenvalue `c₀ψ(−N)/N`. So the root number of every such twist is known, and half of them have
   `L(E^D, 1) = 0` by `L_twistForm_one_eq_zero`.
2. **The central value.** Gross's formula at every discriminant (1.281): `L(E, 1)·L(E^D, 1)` is a square of a
   quaternion class count times an explicit constant. For 32a this became Tunnell's theorem (1.262, 1.283, 1.285).
   For 11a1, 17a1 and 19a1 the same formula is a Tunnell-type criterion: `L(E^D, 1) = 0` exactly when a weighted
   count of the classes of an Eichler order of level `N` vanishes.
3. **The rank.** Kolyvagin over `K = ℚ(√D)` gives `rank E(K) = 1` and `Ш(E/K)[p] = 0`
   (`kolyvagin_rank_and_sha_over_K_of_local`). With `E(ℚ)` of rank 0 and `QuadTwist.lean`'s `E(K)⁻ ≅ E^D(ℚ)`, the
   twist has rank 1, generated up to finite index by the minus part of `y_K`:
   - `2·(9, 19)` on 19a1's twist by `−8` (conductor 1216);
   - `(−3, 85)` on 17a1's twist (conductor 1088).

   Restriction and corestriction move `Ш[p]` for odd `p`. Weak BSD for these twists needs, in addition, analytic
   order exactly 1. The sign gives odd order; `L′(E^D, 1) ≠ 0` needs a certified bound, of the kind already used for
   37a1 (`WeakBSDCurves.lean`). These would be the first rank-one curves with the rank, `Ш[p]` and weak BSD all
   reached through Heegner points here.

**The translate.** The class `n ≡ 6 (mod 8)` (1.285) was blocked because `χ₈` and the level 32 share the prime 2, and
the twisting lemma needs them coprime. The way round is an identity on `q`-expansions. If the coefficients of `f`
are supported on `n ≡ 1 (mod 4)`, then `e(n/8) = ζ₈·χ(n)` on that support, with `χ(n) = 1` for `n ≡ 1 (mod 8)` and
`−1` for `n ≡ 5 (mod 8)`. So `f ⊗ χ₈ = ζ₈⁻¹·f(z + 1/8)`, a translate, whose level (64) and Fricke sign can be read
off directly. In general, the level and pseudo-eigenvalue of `f ⊗ χ` when the conductor of `χ` shares primes with
`N` are Atkin–Li theory (1978, recalled). The translate is its simplest case. The general form would give the signs
of all twists, including those at the bad primes.

**Tunnell's converse** (`c(n) ≠ 0` ⇒ `n` not congruent) is Coates–Wiles for the CM curves `E_n`. It needs S7: additive
reduction at 2, and Kolyvagin with a Cartan-normaliser image in place of surjectivity. The construction sheet is
`docs/TUNNELL-ALL-N.md` §10. Short of Coates–Wiles, the 2-isogeny descent of 1.293 applies to every `E_n`
(`a = 0`, `b = −n²`), and on Genocchi's four families (`n = p ≡ 3`, `2p` with `p ≡ 5`, `pq` with `p ≡ q ≡ 3`, `2pq`
with `p ≡ q ≡ 5 (mod 8)`) it gives rank 0 by local obstructions alone. With Tunnell's formula, weak BSD follows wherever `c(n) ≠ 0`. On the
first two families a sign-orbit count gives `c(n) ≡ 4 (mod 8)`; on the other two `c(n) ≡ 8 (mod 16)` for every `n`
tested, which still needs a proof. Done for all four families (1.295, 1.298; F4 through `h(−8pq) ≡ 4 (mod 8)`, Rédei's criterion and Gauss's three-squares theorem).

## 5. The shape of the scaled statements

The base supports a hierarchy of statements, each the generalisation of the one before:

1. **Per curve** (now ten, with T010): `strongBSD_curve17a1`, …
2. **Per family, with data** (now: genus-one prime levels, `strongBSD_of_prime_level_heegner`; with T010, isogeny
   edges). The hypotheses are finite data plus a few objects: a bridge, a Heegner system, descents at the Eisenstein
   primes. A curve enters by producing the data, by script and certificate.
3. **Conditional general theorems.** "For every prime `N` and every rational newform `f` of level `N` with
   `L(f, 1) ≠ 0`, the optimal curve has rank 0, `Ш` is finite, and BSD holds away from the primes dividing
   `2·n·∏ c_v`." Needs S1, S2 and S4 for every `N`, and a Heegner point of infinite order. Via S6, that comes either
   per curve (certificates) or uniformly (Gross–Zagier, with a non-vanishing theorem for `L′(E/K, 1)` to choose `K`).
4. **Unconditional general theorems.** Need modularity; out of reach.

Level 2 is where the work now pays most. Every general theorem added there lowers the cost of every later curve.
Level 3 is the target the levels-2 pieces assemble into.

## 6. Suggested order

1. **T010** (Gemini; done, 1.293): the isogeny classes of 17 and 19, and the general isogeny descents (S3).
2. **S4 and S2** (agents; done, 1.289 and 1.290): the refined (h3) at split multiplicative places, and `L(E, 1)/Ω` from any bridge with
   Fricke sign `−1`. Both are restatements of existing arguments in general form; together they remove two of the
   three restrictions of `strongBSD_of_prime_level_heegner`.
3. **S1 at 37** (done: period bridge, central value and finite data, 1.292; the Heegner side and strong BSD for 37b1 with no hypotheses, T011, 1.297): a certified bridge `X₀(37) → 37b1` (rank 0, `Δ > 0`, torsion `ℤ/3`, the scan's
   T-C) and `X₀(37) → 37a1`. These are the first curves beyond genus one, testing the bridge variant of S1.
4. **Twist families** (agent; rank 1, `Ш[p]` and `L(M, 1) = 0` done, 1.294; weak BSD for both twists with no hypotheses, `Ш(M17)[2] = 0` and the generator of `M17(ℚ)`, 1.296; `Ш(M19)[2] = 0`, 1.299): rank 1 and `Ш[p]` for the twists by `−8` of 17a1 and 19a1, from Kolyvagin over
   `ℚ(√−2)` (already proved) and `QuadTwist.lean`; then weak BSD through a certified `L′(E^D, 1) ≠ 0`.
5. **S5**: Poitou–Tate equality and the Cassels–Tate image condition, which turn edge-by-edge isogeny work into one
   theorem. Tau Ceti is building the first upstream (§3, S5); wait for it and bump the pin.
5a. **T012 (done 15 Dec 2026, 1.303), then T014** (Gemini): the Fricke chart at level 73 (curves with `T₀ ≠ O`), then Hecke charts for 67a1 and
   109a1 (1.300). Together they aim at strong BSD for every rank-0 optimal curve of prime level from certified data.
6. **S6, Gross–Zagier** (later): needed for every rank-one leading coefficient and for level 3 without certificates.
