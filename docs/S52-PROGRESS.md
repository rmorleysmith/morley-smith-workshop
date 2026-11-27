# S52 progress: our own constructions in Lean, each pushed until blocked or done

Started 27 November 2026, straight after S51 (`docs/S51-PACKAGE.md`, §10 has the proposal). This is not a Ralph loop:
the work is done directly in the session, one step at a time, each step verified and committed.

**Grading tags.** As in S51: `[Lean]` proved in Lean, no `sorry`, standard axioms; `[script]` asserted by a script;
`[source, P]`, `[source, S]`, `[memory]`, `[hand]`, `[speculation]`. No statement here claims novelty, or progress on
the Hodge conjecture or on BSD. Script checks of published results are labelled *calibration*.

## The owner's words

Recorded verbatim, by the owner's request (27 Nov 2026: "Never any harm in recording my messages verbatim unless they
are complete nonsense. This is work and thoughts which should not be closed off from the community, since it's
valuable to show how we reached our conclusions and what concepts took us there.").

- **27 Nov 2026, relayed by a side session** (the concern that set the direction): "It feels a lot like we're
  reproducing other peoples results without formally verifying our own constructions and pushing them further. It
  might be that we're confirming our machinery agrees, which is correct, but we don't want to waste time endlessly
  reproducing others work without using our own reasoning and approach".
- **27 Nov 2026, relayed by the same side session** (accepting the direction "own constructions in Lean, pushed until
  blocked or done"): "Yes, pass it on with that direction, we're looking to reach some conclusions here within our
  own framework. Once we've hit a blocker or we're stuck, or alternatively don't get stuck whatsoever, then we'll
  package things up neatly so that I can share with others and request some input."
- **27 Nov 2026, relayed by a second side session** (on Euler systems): "Pass them on". The mathematics is in
  `docs/S51-PROGRESS.md`, Leads.
- **27 Nov 2026, to this session** (the go-ahead for S52): "Yes - please continue, baring in mind that we are
  approaching a point soon where I'd like to begin sharing work with the community, and respectfully asking for
  feedback and collaboration. This doesn't mean to take our foot off the pedal, let's push into the unknown now to see
  where our constructions can take us, but take care not to spend a long time running scripts here, since we'd like
  to reach some kind of conclusion with our current reach, before opening the repo to the community.

  Good luck, give me a shout if you need some construction/link/concept. You're doing a great job recording progress,
  and the maths behind all of this, which should make sharing and exposition a lot smoother and more beneficial to
  the community. My comments and input are also recorded nicely, which I appreciate, since we're being up-front with
  how we've been working. We want to show the community how a human and AI can achieve things together in a healthy
  way.

  I want to give the impression that I understand the high level concepts here and transformations, which I do from
  quite a geometric/visual perspective, but I'm deeply interested in progressing and dedicating serious effort to
  learning every cog that goes into this."
- **27 Nov 2026, relayed by a third side session** (on the step-1 worked example): "256 quadruples sounds
  suspiciously like 8^3. It's worth baring in mind at the root level our pattern seems to develop and show itself
  amongst squares and cubes. Ramanujan's taxi-cab numbers too 1728 is 12^3, which is where I think we transition to
  numbers being the sum of two cubes, since we ran out of cubes in our 12 "tones" you know? I guess at some point we
  run out of sums of two cubes and start using sums of three cubes etc. Just a thought relating back to the sum of
  divisors functions and their relationship with Eisenstein series, the lattice and Ramanujan's tau."
- **27 Nov 2026, relayed by the same side session** (after the correction `256 = 4⁴`): "Haha these are the kind of
  silly mistakes I always used to make at school, 4^4. Pass it on, if there's any value, and instruct the main
  session to please continue onwards, using a loop if not requiring input from me. As you can see, if I spot
  something which stands out, I bring it up and we weave it in. I find it useful to step back often and take a look
  at where we've come from and where we're going."

## The steps

| Step | What | Status | Where |
|---|---|---|---|
| 1 | CS-R1, the bottom rung: rank 0 on the level-11 curves | **done** (27 Nov 2026): for 11a3 the descent image is trivial, rank 0, `#E(ℚ) = 5`; for 11a1 rank 0 by the 5-isogeny (1(b)); BSD for 11a1 from three inputs. `Sel₂(11a3) = 1` and `Ш(11a3)[2] = 0` (1(c)). Open: 1(d) the parity route on 37a1 | `TauTrack/S52/Cubic44.lean`, `ParityObstruction.lean`, `Rank11.lean`, `Isogeny11.lean`, `BSD11Three.lean`, `Selmer11.lean` |
| 2 | Stage 7's modular symbols in Lean; `L(E, 1)/Ω = 1/5` at 11 as a rational number | not started | — |
| 3 | CS-L37: the level-37 newform from eta quotients at level `37m` | not started | — |
| 4 | Codimension 2 on `E⁴` in Lean | not started | — |
| 5 | The family `Fam`, with `IsPolarisedBy H (seedP Z)` | not started | — |
| 6 | Stage 13's Lefschetz step in Lean | not started | — |
| 7 | Euler-system pieces (cyclotomic norm relation; `(σ − 1)D = m − N`; Siegel distribution relation; `Δ ≡ η^aη_p^a (mod p)`; block-diagonal restriction) | not started | — |
| 8 | The shareable package | after the others are blocked or done | — |

## Step 1: 11a3 has rank 0, and the image at 2 was not needed (27 Nov 2026)

`tau-track/TauTrack/S52/Cubic44.lean`, `ParityObstruction.lean`, `Rank11.lean`: `[Lean]`, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`), no `sorry`, no `native_decide`; `lake build` passes. Named inputs:
none. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 1". Commits `ff9194e` and the next.

**Objects and morphisms.**
- **The curve.** `E : y² + y = x³ − x²`, Cremona's 11a3 (LMFDB 11.a3; TauCeti's `curve11a3`). It is the modular curve
  `X₁(11)`: its points classify elliptic curves with a point of order 11. Completing the square gives the model
  `W : y² = f(x) = x³ − x² + 1/4`.
- **The cubic field.** `A = ℚ[T]/(f)`. Put `β = 2T`; then `β³ − 2β² + 2 = 0`, and `A = K = ℚ(β)`, of polynomial
  discriminant `−44`. It has one real and one complex place, class number 1 (Minkowski's bound is
  `(4/π)(2/9)√44 ≈ 1.88 < 2`, so there is no ideal to check), and unit rank 1. The cubic is Eisenstein at 2, so `(β)`
  is the only prime above 2 and has norm 2.
- **The descent map** (old: "the `x − T` map"). `μ : E(ℚ) → K^×/(K^×)²`, `P = (x, y) ↦ x − T`, and `μ(∞) = 1`. It is
  a homomorphism with kernel `2E(ℚ)`. So `E(ℚ)/2E(ℚ)` sits inside the square classes of `K`: each rational point
  casts a shadow in `K`, and doubling a point makes its shadow a square.
- **The box.** A shadow is unramified at every prime (away from 2 by TauCeti's general lemma; at 2 because the norm
  of `x − T` is `f(x) = y²`, a square, and `(β)` is the only prime above 2, of norm 2, so the valuation at `(β)` is
  the 2-adic valuation of the norm). The unramified classes form the group
  `A(∅, 2)`, of order `2^{rank of units + 1} = 4`: they are `1`, `−1`, `η`, `−η`, with **`η = 1 − β`**, a unit of
  norm 1 (inverse `β² − β − 1`).
- **The norm.** `N : K^×/□ → ℚ^×/□`. A shadow has norm `y²`, a square; `N(−1) = −1` is not a square. So a shadow is
  `1` or `[η]`.
- **Coordinates.** Every `s ∈ K` is `(U + Vβ + Wβ²)/4` with rational `U, V, W`. In these coordinates
  `16·(1 − β)·s² = iii − ii·β − i·β²` (`eta_mul_sq_coords`), with three quadratic forms:
  - `i = V² + 2UV + 2UW + 4VW + 2W²`,
  - `ii = U² − 2UV − 4VW − 2W²`,
  - `iii = U² + 2V² + 4W² + 4UW + 4VW`.

**Result** `[Lean]`.
- `Cubic44.isPrincipalIdealRing`, `Cubic44.units_rank_eq_one`, `Cubic44.eq_span_generator_of_two_mem`: the field.
- `card_selmerGroupA_empty_curve11a3Model`: `#A(∅, 2) = 4`.
- `no_rat_point`: the system `i = 0`, `ii = 2` has no rational solution. `no_rat_one`: the system `i = 0`, `ii = 0`,
  `iii = 1` has none.
- `eta_mul_sq_ne_point`: **`x − T ≠ η·s²` for every rational `x` and every `s ∈ K`.** `eta_mul_sq_ne_one`: `η` is not
  a square.
- `range_μ_curve11a3Model_eq_bot`: **the image of the descent map is trivial**, that is, `E(ℚ) = 2E(ℚ)`.
- `finrank_point_curve11a3`: **the rank of 11a3 over `ℚ` is 0.**
- `card_point_curve11a3`: **`#E(ℚ) = 5`** (with TauCeti's `card_torsion_curve11a3`): `∞`, `(0, 0)`, `(0, −1)`,
  `(1, 0)`, `(1, −1)`.

**What was thought to be needed, and was not.** The construction sheet CS-R1 (`docs/S51-PROGRESS.md`) recorded: "the
last cut, `η ∉ μ(E(ℚ₂))`, still needs the image at 2", a piece of 2-adic analysis (the totally ramified extension
`ℚ₂(β)`, its squares, a case analysis on `x`) that no library has. The cut can be made without leaving `ℚ`. The
statement "`x − T = η·s²`" is, in the coordinates of `s`, the pair `i = 0`, `ii = 1/2` (scaled: `ii = 2`), and `x` does
not appear in it. Clearing denominators gives integers `(a, b, c, d)` with `i(a, b, c) = 0` and
`ii(a, b, c) = 2d²`. Modulo 4 these force `a`, `b`, `c`, `d` all even; dividing by 2 gives a smaller solution; so
`d = 0`. That is an infinite descent at the prime 2, done on four integers.

**Worked example.**
- *A shadow that is a square.* The point `(0, 0)` has shadow `0 − T = −β/2`. With `s = (β² − 2)/2`:
  `s² = (β⁴ − 4β² + 4)/4`, and `β⁴ = 4β² − 2β − 4`, so `s² = −2β/4 = −β/2`. The shadow is a square, as it must be:
  `(0, 0)` has order 5, so it is twice the point `3·(0, 0)`.
- *Why `η` cannot be a shadow.* Suppose `i(a, b, c) = 0` and `ii(a, b, c) = 2d²` in integers.
  - `i = b² + 2(ab + ac + 2bc + c²)`, so `b` is even.
  - `ii = a² − 2ab − 4bc − 2c² = 2d²`, so `a` is even.
  - Then `i ≡ 2c² (mod 4)`, so `c` is even; and `ii ≡ 0 ≡ 2d² (mod 4)`, so `d` is even.
  - All four are even. In Lean this is one `decide` over the 256 quadruples of `ℤ/4`.

**The picture.** The two equations `i = 0`, `ii = 2d²` cut out a curve `C_η` in projective 3-space: an intersection of
two quadrics, of genus 1. It is the **2-covering** of `E` belonging to the class `η` (old: "principal homogeneous
space"; a curve that becomes `E` once it has a point, and maps to `E` by a map of degree 4 that "halves" points). A
rational point of `E` with shadow `η` would be the image of a rational point of `C_η`. The parity argument says
`C_η` has no point over `ℚ`, because it has none modulo 4 in lowest terms; it has no point over `ℚ₂` either. The box
of four classes is four such curves; `−1` and `−η` are thrown out by the norm, `η` by parity, and the one left, the
class `1`, is `E` itself.

**Analogy** (analogy only). A selection rule. The square classes are the possible "charges" of a point; the norm is
one conserved quantity and kills two of the four; the parity of the coordinates modulo 4 is a second, and kills the
third. Only the neutral state is allowed, so nothing new can be made by halving: `E(ℚ) = 2E(ℚ)`.

**Sources.** Nothing here is new mathematics. That `X₁(11)` has only its five rational cusps is Billing and Mahler
(1940, `[source, S]`: `docs/S51-SOURCES.md` §2), and it is the statement that no elliptic curve over `ℚ` has a
rational point of order 11 (the moduli reading is `[source, S]`, not formalised). Descent by intersections of two
quadrics is classical (Cassels, *Lectures on Elliptic Curves*, `[memory]`). What is ours is the formal proof and the
route: the local condition at 2 is replaced by a descent on the coordinates.

**Ladder line.**
- **Rung.** Rank 0, the bottom rung of the point ladder, now in Lean for 11a3, with no named input. S51 had ranks
  1, 2, 3 in Lean and rank 0 only by script.
- **Twin.** On the cycle ladder the bottom rung is `ρ = 2` for a product of non-isogenous curves
  (`finrank_hodgeClasses_two`): no extra class, as here no extra point.
- **The eta quotient.** `E = X₁(11)`, and its five rational points are cusps (`[source, S]`). On the quotient
  `X₀(11)` (11a1) the cuspidal group has order `n₁₁ = 5` and carries the divisor `5(0) − 5(∞)` of
  `(η(z)/η(11z))¹²` (S48 7(b)).
- **Landscape.** The field of discriminant `−44` belongs to the level 11: `−44 = −4·11`.

**Ledger rows** (S52).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 1: the descent image of 11a3 is trivial | `E(ℚ) = 2E(ℚ)`, rank 0, `#E(ℚ) = 5` | pursued: `finrank_point_curve11a3`, `card_point_curve11a3` | `Rank11.lean` |
| Step 1: rank 0 for 11a3 | rank 0 for 11a1 (Cremona; TauCeti's `curve11a2`), the curve of S48's `BSDInputs11`, by the 5-isogeny `X₁(11) → X₀(11)` | pursued, step 1(b): `isogeny11`, `finrank_point_curve11a2`, `birchSwinnertonDyer_11a1_of_three` | `Isogeny11.lean`, `BSD11Three.lean` |
| Step 1: `Sel₂` | `range μ = ⊥` is proved, not `Sel₂ = 1`: the Selmer group of TauCeti is defined by completions, and the parity lemma is about rational coordinates. `Sel₂(11a3) = 1` needs the same lemma over `ℚ₂` (the forms have no primitive zero modulo 4, so none over `ℤ₂`) | pursued, step 1(c): `selmerGroup₂_curve11a3Model_eq_bot` | `Selmer11.lean` |
| Step 1: the method | the same coordinates give `C_m` for every unramified class `m` of a curve `y² + y = cubic`; a class is excluded when its pair of quadrics has no primitive zero modulo a power of 2. For 37a1 the real place did this job; the parity route may do it too | to test on 37a1 (`t = θ − 1` there) | step 1(d), not started |
| Step 1: `X₁(11)(ℚ)` has five points | no elliptic curve over `ℚ` has a rational point of order 11 (Billing–Mahler), given the moduli interpretation | out of scope: the moduli interpretation of `X₁(11)` is in no library | — |
| Step 1: `ShaTwo.lean`'s identity `#Sel₂ = 2^r·#E[2]·#Ш[2]` | with `Sel₂(11a3) = 1` it would give `Ш(11a3)[2] = 0` | pursued, step 1(c): `sha_torsionBy_two_curve11a3Model` | `Selmer11.lean` |

## Step 1(b): the 5-isogeny `X₁(11) → X₀(11)`, rank 0 for 11a1, and BSD from three inputs (27 Nov 2026)

`tau-track/TauTrack/S52/Isogeny11.lean`, `BSD11Three.lean`: `[Lean]`, standard axioms, no `sorry`; `lake build`
passes. Named inputs of the last theorem: three (below). Outline: `docs/PROOF-OUTLINES.md`, "S52 step 1(b)". The
cofactor was found by a short script (polynomial division, a certificate search); Lean checks it.

**Where we came from, where we are going.** The level 11 has been with the project since the June corpus: the form
`η(z)²η(11z)²`, the 5 of S35–S36 (`ElevenFive/`), the congruence `τ(n) ≡ a_n (mod 11)` (S48 7(a)), and S48's BSD
theorem for 11a1 from four named inputs. One of the four was the rank. S51 checked it by script and recorded a wall
(CS-R1). Step 1 removed the wall for the neighbouring curve 11a3; this step carries the result across to 11a1 along
the map that forgets a point of order 11 down to its subgroup. Three inputs are left, and steps 2 and 3 (modular
symbols, the newform) are aimed at them.

**Objects and morphisms.**
- `E₃ : y² + y = x³ − x²` (11a3, `X₁(11)`), and `E₁ : y² + y = x³ − x² − 10x − 20` (Cremona's 11a1, `X₀(11)`;
  TauCeti's `curve11a2` and S48's `E11Q`, because TauCeti uses LMFDB labels).
- `Φ = {∞, (0, 0), (0, −1), (1, 0), (1, −1)} ⊂ E₃(ℚ)`, the subgroup of order 5 (all of `E₃(ℚ)`, by step 1).
- **The function field** `ℚ(E₃)` (old: "the field of rational functions on the curve"): fractions of polynomials in
  `x` and `y`, with `y² + y = x³ − x²`.
- **An isogeny** `E₃ → E₁` (old: "a rational map that is a homomorphism"), in TauCeti's form: a homomorphism of
  fields `ℚ(E₁) → ℚ(E₃)` going the other way (the *pullback*: a function on `E₁` becomes a function on `E₃` by
  composing with the map), which sends the point at infinity to the point at infinity.
- **Vélu's formulas** (1971): for a finite subgroup `Φ`, add up a function over its translates. Here
  - `X′ = x + 1/x² + 2/(x − 1) + 1/(x − 1)²`,
  - `Y′ = y − (2y + 1)·(1/x³ + 1/(x − 1)³ + 1/(x − 1)²)`.
  The poles of `X′` are at `x = 0`, `x = 1` and infinity: the five points of `Φ`, each a double pole, so the map has
  degree `10/2 = 5` `[hand]`.

**Result** `[Lean]`.
- `equation_veluX11_veluY11`: **`Y′² + Y′ = X′³ − X′² − 10X′ − 20` in `ℚ(E₃)`.** Over the common denominator
  `D = x(x − 1)`, with `X′ = N_X/D²` and `Y′ = N_Y/D³`, it is
  `N_Y² + N_Y·D³ − N_X³ + N_X²D² + 10N_XD⁴ + 20D⁶ = c(x)·(y² + y − x³ + x²)` (`velu11_cleared`), with
  `c(x) = x¹² − 6x¹¹ + 11x¹⁰ − 12x⁹ + 31x⁸ − 54x⁷ + 61x⁶ − 60x⁵ + 76x⁴ − 84x³ + 60x² − 24x + 4`.
- `infinityPlace_veluX11`: `X′` has a double pole at infinity; `transcendental_veluX11`.
- `isogeny11 : Isogeny W3 W1`: the isogeny `E₃ → E₁`.
- `finrank_point_curve11a2`: **the rank of 11a1 over `ℚ` is 0**, by TauCeti's `finrank_pointModTorsion_eq`
  (isogenous curves have the same rank) and step 1.
- `birchSwinnertonDyer_11a1_of_three`: **BSD for 11a1 in TauCeti's form from three named inputs**
  (`BSDInputs11Three`): modularity, Manin constant 1, `Ш` trivial. S48 needed four.

**The three inputs** (unchanged from S48 and S51; `docs/S51-INPUTS.md`, rows 6, 7′, 9). None contains the
conclusion: each is a statement about one object (the `L`-series, a period, `Ш`), and the conclusion needs all
three with the proved rank, torsion and Tamagawa number. None is proved here.

**Worked example.** Take `x = 2` on `E₃`: `y² + y = 4`, so `2y + 1 = ±√17`.
- `X′ = 2 + 1/4 + 2 + 1 = 21/4`.
- `2Y′ + 1 = (2y + 1)(1 − 2/8 − 2 − 2) = −(13/4)(2y + 1)`, so `(2Y′ + 1)² = 169·17/16 = 2873/16`.
- On `E₁`: `4(X′³ − X′² − 10X′ − 20) + 1 = 4·2857/64 + 1 = 2873/16`. The two agree.
- The five rational points of `E₃` all go to infinity (they are the poles). So the five rational points of `E₁`
  are not images of rational points of `E₃`: the map on rational points is zero, and both groups are `ℤ/5`.

**The picture.** `X₁(11)` is a five-sheeted cover of `X₀(11)`: over a point "an elliptic curve with a subgroup of
order 11" lie the five ways (up to sign) of choosing a generator. `Φ` permutes the sheets, and `X′`, `Y′` are the
simplest functions that do not see the permutation, since they are sums over it. A homomorphism between curves
cannot change the rank, because composing with the map back (the dual isogeny) is multiplication by 5, which loses
only torsion.

**Analogy** (analogy only). Averaging over a symmetry group to get an invariant: `X′` is `x` averaged over the five
translations, as a crystal's density is an average over lattice translations. The quotient curve is the unit cell.

**Ladder line.**
- **Rung.** Rank 0 for 11a1, in Lean, and BSD at the bottom rung now rests on three inputs.
- **Twin.** On the cycle side the graph of an isogeny is itself a cycle on `E₃ × E₁`: `ρ(E₃ × E₁) = 3`, from
  `finrank_hodgeClasses_three` once `Hom(E₃, E₁) = ℤ` is known. The isogeny built here is that class's source.
- **The eta quotient.** `(η(z)/η(11z))¹²` is a function on `X₀(11) = E₁` with divisor `5(0) − 5(∞)` (S48 7(b)). Its
  pullback to `E₃` along `isogeny11` is a function on `X₁(11)`: not computed.
- **Landscape.** The 5 of level 11 appears a third time: `n₁₁ = 5`, `#E(ℚ) = 5`, and the degree of this map.

**Ledger rows** (S52, step 1(b)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 1(b): `isogeny11` | rank 0 for 11a1; `BSDInputs11.rank` is a theorem | pursued: `finrank_point_curve11a2`, `birchSwinnertonDyer_11a1_of_three` | `Isogeny11.lean`, `BSD11Three.lean` |
| Step 1(b): rank 0 and S48's `card_torsion_curve11a2` | `#E₁(ℚ) = 5` | pursued, step 1(c): `card_point_curve11a2` | `BSD11Three.lean` |
| Step 1(b): the isogeny has degree 5 and kernel `Φ` | TauCeti's `degree_veluIsogeny` and `ker_veluIsogeny` hold for `veluIsogeny`; for `isogeny11` they need the identification with it (`eq_veluCurve_of_equation`, with Vélu's sums evaluated) | out of scope for S52: the rank needs only that the map is not zero | — |
| Step 1(b): the graph of `isogeny11` | a divisor class on `E₃ × E₁`, the third class of `ρ = 3` (S51 5(a) on complex tori) | recorded; joining TauCeti's algebraic isogenies to S51's lattice model is CS5-type work | — |
| Step 1(b): the pullback of `(η(z)/η(11z))¹²` to `X₁(11)` | its divisor is supported on the cusps of `X₁(11)`, among them the five rational points | recorded as a lead | Leads |
| Step 1(b): three inputs left | modularity and the Manin constant are statements about modular symbols and the newform: steps 2 and 3 | later steps | 2, 3 |

## Step 1(c): the 2-Selmer group of 11a3 is trivial, and `Ш(11a3)[2] = 0` (27 Nov 2026)

`tau-track/TauTrack/S52/Selmer11.lean` (with new lemmas in `ParityObstruction.lean`, and `eq_one_or_eq_unitEta`
split out in `Rank11.lean`): `[Lean]`, standard axioms, no `sorry`; `lake build` passes (24629 jobs). Named inputs:
none. Outline: `docs/PROOF-OUTLINES.md`, "S52 step 1(c)".

**Where we came from, where we are going.** Step 1 showed that the class `η` is not the shadow of a *rational*
point. That gives the rank. The Selmer group and `Ш` ask a finer question, the one S51's stage 9(e) answered for
37a1, 389a1 and 5077a1: is `η` the shadow of a point over every completion of `ℚ`? If it were, `η` would be an
element of `Ш`: a curve with points everywhere locally and none globally. This step shows it already fails at 2.
With it the level-11 rung has everything the higher rungs have (rank, torsion, `Sel₂`, `Ш[2]`). Next is 1(d): the
same method on 37a1, where S51 used the real numbers.

**Objects and morphisms.**
- **The completion `ℚ₂`** (the 2-adic numbers; in Lean `v.adicCompletion ℚ` for the place `v = 2`) and its
  **valuation ring** `ℤ₂` (old: "the 2-adic integers"): the elements of size at most 1. Every element of `ℚ₂` is in
  `ℤ₂` or has its inverse there.
- **Reduction** `ρ : ℤ₂ → ℤ/4`, a ring homomorphism (Mathlib's `PadicInt.toZModPow 2`, carried to the completion by
  `PadicInt.adicCompletionIntegersEquiv`).
- **The local condition at a field `L ⊇ ℚ`** (TauCeti's `localCondition L`): the square classes of `K` whose image
  over `L` is the shadow of a point of `E(L)`.
- **The 2-Selmer group** `Sel₂`: the classes of square norm that satisfy the local condition at every completion.
  It contains the shadows of rational points. **`Ш[2]`** is what is left over:
  `#Sel₂ = 2^rank·#E(ℚ)[2]·#Ш[2]` (S51 `ShaTwo.lean`).

**Result** `[Lean]`.
- `exists_scaling`: four elements of `L`, not all zero, can be divided by one of them so that all lie in the
  valuation ring and one of them is `1`.
- `no_point_of_valuationSubring`, `no_one_of_valuationSubring`: the two systems of step 1 have no solution over a
  field with a valuation ring `O` and a homomorphism `O → ℤ/4`. `cubic44_ne_zero_of_valuationSubring`: the cubic
  `β³ − 2β² + 2` has no root there.
- `unitEta_notMem_localCondition`: `[η]` fails the local condition at such a field.
- `selmerGroup₂_curve11a3Model_eq_bot`: **`Sel₂ = 1`** for the model of 11a3, for every auxiliary family of local
  conditions.
- `sha_torsionBy_two_curve11a3Model`: **`Ш[2] = 0`** for TauCeti's `Ш` of the model.
- `card_point_curve11a2`: `#E(ℚ) = 5` for 11a1 (rank 0 from step 1(b), torsion from S48).

**Worked example: the descent in one step.** Over `ℚ` step 1 halved a solution again and again. Over `ℚ₂` one
normalises first. Take `(U, V, W, D) = (1/2, 3, 5/4, 1)`. The 2-adic sizes are `2, 1, 4, 1`; the largest belongs to
`W = 5/4`. Divide by it: `(2/5, 12/5, 1, 4/5)`. All four are now 2-adic integers and one of them is `1`. Their
reductions modulo 4 are `(2, 0, 1, 0)` (since `1/5 ≡ 1`). The equations are homogeneous, so they still hold; modulo 4
they would force all four reductions to be even; `1` is odd. So no solution, whatever the equations' right sides.

**The picture.** The curve `C_η` (two quadrics in projective 3-space) has no point over `ℚ₂`. Projective space over
`ℚ₂` is compact: every point has coordinates in `ℤ₂` with one coordinate equal to 1. So "no point modulo 4 with a
unit coordinate" is the whole story, and the infinite descent of step 1 is this compactness unrolled.

**Analogy** (analogy only). Normal ordering before taking a limit: divide by the largest scale so that nothing
blows up, then read off the leading behaviour. The 2-adic numbers make the "largest scale" well defined.

**Ladder line.**
- **Rung.** The bottom rung now has `Sel₂` and `Ш[2]` in Lean, as the rungs 1, 2, 3 have from S51.
- **Twin.** `Ш` for points is the Brauer group for cycles (S51 5(d), 12(D)): a class that is everywhere locally
  trivial. Here it is 2-torsion-free; over `𝔽_p(E)` the twin statement was `#Br` odd.
- **The eta quotient.** Not used.
- **Landscape.** The obstruction lives at the prime 2 because the descent is by 2; the level 11 enters only
  through the field of discriminant `−44`.

**Ledger rows** (S52, step 1(c)).

| From | Implication | Status | Where |
|---|---|---|---|
| Step 1(c): `Sel₂(11a3) = 1` | `Ш(11a3)[2] = 0` | pursued: `sha_torsionBy_two_curve11a3Model` | `Selmer11.lean` |
| Step 1(c): `Ш[2] = 0` for 11a3 | `Ш[2] = 0` for 11a1: `Ш[2]` is not an isogeny invariant in general, but the isogeny has odd degree 5, so the 2-parts agree `[hand]` | open: needs the map on `Ш` along `isogeny11` (TauCeti has `Ш` and isogenies, not their composite) | step 1(e), not started |
| Step 1(c): `BSDInputs11Three.sha` asks `#Ш(11a1) = 1` | the 2-part would follow from the row above; the odd part needs Euler systems and the Eisenstein ideal (S51 Leads) | recorded | S51 Leads |
| Step 1(c): the lemmas are stated for any field with a valuation ring reducing modulo 4 | they apply to every finite extension of `ℚ₂` in which 2 is unramified; a base field other than `ℚ` | recorded, no use yet | — |
| Step 1(c): `exists_scaling` | the same normalisation gives "no primitive zero modulo `p^k` implies no zero over `ℚ_p`" for any homogeneous system: the tool for 1(d) and for the cubes lead (modulo 9) | later steps | 1(d), queue row 6 |

### CS-R1b: from 11a3 to 11a1 (the curve of `BSDInputs11`)

**Closed in step 1(b)** (below): the identification did not need TauCeti's `veluCurve`. Vélu's two functions were written down, their equation proved with an explicit cofactor, and the `Isogeny` built directly. The sheet is kept as written.

- **Objects.** `E₃ = ` 11a3, `E₁ = ` Cremona 11a1 `: y² + y = x³ − x² − 10x − 20` (TauCeti's `curve11a2`, S48's
  `E11Q`). The subgroup `Φ = ⟨(0, 0)⟩ ⊂ E₃(ℚ)` of order 5. The quotient map `E₃ → E₃/Φ = E₁`, an isogeny of degree 5:
  it is the forgetful map `X₁(11) → X₀(11)`.
- **How they interact.** TauCeti: `Hom W₁ W₂` (a map from the coordinate ring of `W₂` to the function field of `W₁`);
  `finrank_pointModTorsion_eq`: a non-zero `Hom` gives equal ranks modulo torsion. So one non-zero `Hom` between
  the two curves, in either direction, moves rank 0 from `E₃` to `E₁`.
- **What exists.** `veluIsogeny W Φ : W → veluCurve W Φ` for any finite subgroup, and `eq_veluCurve_of_equation` to
  identify the quotient: a curve whose equation Vélu's coordinates satisfy is the quotient.
- **What is missing.** The identification: that Vélu's two functions `X′`, `Y′` in the function field of `E₃`
  (sums of translates by the four non-zero points of `Φ`) satisfy the equation of `E₁`. It is one identity of
  rational functions of degree 5 on `E₃`. Also the bridge from `finrank ℤ (PointModTorsion W)` to
  `finrank ℤ W.Point`, if TauCeti does not state it.
- **What works nearby.** Stage 3 of S51 has the quotient by script. TauCeti has no worked example of a Vélu
  identification to copy.
- **To read.** TauCeti `Isogeny/Velu/Coordinates.lean`, `Equation.lean`, `Isogeny/Hom/Basic.lean`,
  `MordellWeil/PointModTorsion/Isogeny.lean`; Vélu 1971.
- **Why it matters.** With it, `BSDInputs11.rank` is a theorem, and BSD for 11a1 in TauCeti's form rests on three
  inputs: modularity, the Manin constant, and `Ш` trivial.

## Leads

- (owner, 27 Nov 2026) **Squares, cubes and 1728.**
  - `256 = 4⁴`: four unknowns modulo 4. Powers of 2 appear because the descent is at 2.
  - `1728 = 3·240 + 2·504` is the coefficient of `q` in `E₄³ − E₆²`, so `Δ = (E₄³ − E₆²)/1728`: a cube minus a
    square, with the exponents 3 and 2 as the multipliers of `240 = 240σ₃(1)` and `504 = 504σ₅(1)`. `[Lean]` in
    Mathlib (`LevelOne/GradedRing.lean`, the coefficient 1728); in our corpus `SerreDerivative/Basic.lean` and
    `Orbifold/WeightedHopf.lean` use it. This is the link from the divisor sums `σ₃`, `σ₅` to the lattice and `τ`.
  - 2-descent works in `K^×` modulo squares; 3-descent works in `K^×` modulo cubes and is natural on the curves
    `y² = x³ + k` with `j = 0`. `j = 1728` is `E_i`. `12 = lcm(4, 6)`, the orders of the two special automorphism
    groups `[hand]`.
  - `1729 = 12³ + 1³ = 10³ + 9³` (and `1728 = 12³` is one cube). "`n` is a sum of two rational cubes" says the curve
    `x³ + y³ = n`, of `j = 0`, has a rational point: a rank question on the point ladder. Whether the curve of 1729
    has rank 2 is `[memory]`, unchecked.
  - Sums of three cubes: the only known obstruction is `n ≡ ±4 (mod 9)` (cubes are `0, ±1` modulo 9), `[memory]`. It
    is the same kind of argument as step 1's lemma, with 9 in place of 4.
  - Given before: the owner raised taxicab numbers on 16 Nov 2026, with the cube and hexagon remark. The note made
    then: `x³ + y³ = (x + y)(x + ρy)(x + ρ²y)` over the Eisenstein integers `ℤ[ρ]`, so a sum of two cubes is a norm
    from the hexagonal lattice times `x + y`. That is the 3-descent's field: `ℚ(ρ)` plays for `j = 0` the part that
    `ℚ(β)` played in step 1.
  - **A possible step** (queue row 6): the method of step 1 on a `j = 0` curve. Either the congruence obstruction
    modulo 9 for `x³ + y³ = n` in Lean, or the coordinates of a 3-descent (`x − T` replaced by `y − √k` in
    `ℚ(√k)^×` modulo cubes).

## Queue

| Order | Result | Step | Status |
|---|---|---|---|
| 1 | Rank 0 for 11a3 by the parity descent | 1 | done |
| 2 | The 5-isogeny `E₃ → E₁` as a `Hom`; rank 0 for 11a1; `BSDInputs11.rank` discharged | 1(b) | done |
| 3 | `Sel₂(11a3) = 1` and `Ш(11a3)[2] = 0` | 1(c) | done |
| 4 | The parity route on 37a1, replacing the real cut | 1(d) | next |
| 5 | Steps 2–7 of the table above | 2–7 | not started |
| 6 | The parity method on a `j = 0` curve (`x³ + y³ = n` modulo 9, or 3-descent coordinates) | lead | not started |
