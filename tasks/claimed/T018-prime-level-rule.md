# T018: the prime-level rule — one theorem, one generator, the curves of prime conductor up to 700, and the first nontrivial Ш

Claimed: Gemini (Antigravity), 2026-12-16, branch `task/T018-prime-level-rule`

Base branch: the tip of `deep/2026-12-14-part2` that contains the merge of T017 (pull request 31).
Folders for new files: `tau-track/TauTrack/PrimeLevel/` (the general statements) and `tau-track/TauTrack/Level{N}/`
(per-level files, as in T017). Existing files that may change: `scripts/numerics/prime_level/` only.
Size estimate: open-ended; Stage 1 and Stage 2 alone are of the size of T017. Written: 16 Dec 2026.

## Goal

After T017, every isogeny class of rank 0 and prime conductor `N < 300` has strong BSD in Lean with no hypotheses:
11, 17, 19, 37b, 67, 73, 89b, 109, 113, 139, 179 and 233. That is twelve classes, counting all their curves. Each one is
an instance of the same pipeline, but each is still its own theorem. This task turns the pipeline into a rule:

1. **One general theorem.** For a prime `N` and an elliptic curve `E` over `ℚ`, a structure
   `PrimeLevelCertificate N E` whose fields are exactly the per-curve data, and
   `strongBSD_of_primeLevelCertificate : PrimeLevelCertificate N E → StrongBSD E`, proved once. The per-curve data
   are the modular parametrisation, the charts, the base Heegner point, the saturation, the descent and the local
   data. Every field should be data checked by `decide` or by a small kernel computation, not a proposition proved by
   hand. The existing headline theorems (T012, T014, T017) should become instances.
2. **One generator, end to end.** `generate.py N` emits every module from `N` alone, including the newform. See
   "Links" below: the quaternion side now comes from a generator at any prime.
3. **The sweep beyond 300.** Every isogeny class of rank 0 and prime conductor `300 < N < 700`, through the generator,
   with as few hand edits as possible. Record each failure and the general piece it calls for.
4. **Stretch: 571a1, the first curve of prime conductor with nontrivial Ш.**

## The census (PARI, 16 Dec 2026)

Rational newforms of prime level below 700, by analytic rank (`mfsplit` and `lfunorderzero`):

- **Rank 0, 25 classes.** Done (12): 11, 17, 19, 37, 67, 73, 89, 109, 113, 139, 179 and 233. Remaining (13): 307
  (four classes), 353, 431, 443, 503 (two classes), 557, 571, 593 and 659.
- **Rank 1, 28 classes:** 37, 43, 53, 61, 79, 83, 89, 101, 131, 163, 197, 229, 269, 277, 331, 347, 359 (two), 373, 431,
  443 (two), 467, 503, 557, 593, 659 and 677. These are not part of this task.
- **Rank 2, 5 classes:** 389, 433, 563, 571 and 643. These are not part of this task.

Stage 0 finds the optimal curve of each remaining class and its isogeny class, with torsion, Tamagawa numbers,
`L/Ω`, the modular degree, `a₂`, the Heegner fields, and the route that T017's generator would take.

**571a1** is `[0, −1, 1, −929, −10595]`, with `Δ = −571`. Its torsion is trivial, `c₅₇₁ = 1`, `L/Ω = 4`, the
analytic order of Ш is 4, the modular degree is 120, and its isogeny class has one curve. `a₂ = 0`, `a₃ = 2` and
`a₅ = −2`. The 2-torsion cubic is irreducible. PARI's `ellrank` gives `[0, 0, 2, []]`, so the 2-Selmer group shows
`Ш[2] ≅ (ℤ/2)²`. 571 splits in the class-number-one fields of discriminant −7, −8, −19 and −67 (and −3).

## Stages

0. **Census and routes.** For the thirteen remaining classes: models, data, and which stage of T017's generator
   handles each without change. Also list where the generator needs a new piece, for example:
   - curves with trivial 2-torsion and a large cubic field;
   - an odd prime dividing the Heegner index;
   - an isogeny class with an odd isogeny;
   - `a₂ = 0`, which changes the Hecke chart at 2.
1. **Modularity from the quaternion side.** At a prime level the corpus now has, from one generator (STRUCTURES 1.312,
   `TernarySplit/Q{p}*`, `BrandtEigenline.lean`, `BrandtThetaCompare.lean`):
   - the Brandt system;
   - each curve of conductor `p` as an eigenline `φ_E`;
   - the cusp form `form{p}_c` with `B(m)φ_E = λ(m)·φ_E` for every `m`, and `λ(ℓ) = a_ℓ(E)` for primes `ℓ` up to
     Sturm's bound.

   T017's newforms at 89 and 113 are signed sums of theta series with exactly the signs of the Brandt eigenvector.
   Make one generic theorem that takes the Brandt eigenline and the Honda parametrisation identity and gives
   `E.LFunction n = (qExpansion 1 f).coeff n` for every `n`. This replaces the per-level `Newform{N}` and
   `Modularity{N}` files. `gen_quat.py N`, `gen_brandt_system.py N --scheme q` and `gen_quat_eigen.py N` (see
   `scripts/numerics/ternary_split/README.md`) produce the quaternion side.
2. **The general theorem** `strongBSD_of_primeLevelCertificate`. It should have the fewest fields that the twelve done
   classes all fit, with every field decidable data. Then re-derive the T012, T014 and T017 headlines as instances,
   at least two of them, to show the fit.
3. **The sweep** of the thirteen classes, through `generate.py`. Each class counts as done when its strong BSD
   theorem has no hypotheses. For a class the generator does not yet handle, record the missing general piece and
   build it, if it is general.
4. **Stretch: 571a1.** Strong BSD with `#Ш = 4`. The pieces:
   - `Ш[2] ≅ (ℤ/2)²` from a 2-descent over the cubic field;
   - `Ш[2^∞] = Ш[2]`, from a second descent or from the Cassels–Tate pairing (Ш finite, `#Ш` a square);
   - `Ш[p] = 0` for odd `p`, by Kolyvagin through a Heegner field.
   This is the first prime-conductor curve where the order of Ш enters the formula as a number other than 1.

## Links to the reviewer's current work

- **The Brandt module at any prime** (1.312). `Q{p}Eigen` at 13 levels; the generators are in
  `scripts/numerics/ternary_split/`.
- **Completeness of the class lists and Eichler's mass formula** (in progress, branch `deep/mass-formula`). When it
  lands, the Brandt module is provably the whole supersingular module at each generated level.

## Acceptance

- Every build runs under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0`, with 0 warnings in the
  new folders. There is no `sorry`, `admit`, `axiom` or `native_decide`, and `decide +kernel` is used only for light
  checks.
- `#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for the general theorem and every headline.
- `stage0_check.py --all` passes under 4 GB.
- The report lists what is open, with the searches behind each item (Mathlib, TauCeti, the corpus).

## Report

(Filled in by the claimant.)
