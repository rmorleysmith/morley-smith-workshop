# The Birch–Swinnerton-Dyer statements here and in OpenAI's release, combined

20 December 2026 · STRUCTURES 1.491 ·
Lean: [`BSDReduction/LeadingTerm.lean`](../tau-track/TauTrack/BSDReduction/LeadingTerm.lean),
[`BSDReduction/CongruentNumbers.lean`](../tau-track/TauTrack/BSDReduction/CongruentNumbers.lean)

On 20 December 2026 OpenAI published Lean developments whose final theorems state, for every
elliptic curve over ℚ, that the order of vanishing of the L-function at 1 is the Mordell–Weil
rank and that the Tate–Shafarevich group is finite. Those two statements are two of the three
clauses of the strong Birch–Swinnerton-Dyer statement used in this workshop. The third clause,
the value of the leading coefficient, is the one this workshop has worked on: it is proved here
in Lean for twenty-five curves and reduced, in four infinite families of quadratic twists, to
the order of one finite group.

The method behind the families began in the files of June 2026, which place an arithmetic
function on a lattice, compose forms by multiplying them, and state the conjecture on an
abstract package of L-data; [`JUNE-THREAD.md`](JUNE-THREAD.md) gives that thread with its
dated evidence.

This document sets the two bodies of work side by side: the exact statements on each side, what
is proved on each side, which gap of one is addressed by the other, and the statements that
follow when the two are put together. Section 7 records the verification status of both sides.

## 1. The three clauses

All statements below are in the vocabulary of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
restated verbatim in
[`BSDBridge/Statements.lean`](../tau-track/TauTrack/BSDBridge/Statements.lean). For an elliptic
curve E over ℚ, `StrongBSD E` asserts that there is a function L, meromorphic on ℂ and equal to
the L-series of E for Re s > 3/2, such that

| Clause | Statement |
|---|---|
| **R** (rank) | the order of L at s = 1 is the rank of E(ℚ) |
| **S** (finiteness) | the Tate–Shafarevich group Ш(E/ℚ) is finite |
| **L** (leading term) | the leading coefficient of L at s = 1 is Ω · Reg · #Ш · ∏ c_p / #E(ℚ)_tors² |

`WeakBSD E` is clause R alone. The general statement divides by √|disc K|, which is 1 over ℚ.
Tau Ceti's statement `WeierstrassCurve.BirchSwinnertonDyer`
has the same content with its own definitions of the period, the regulator, the Tamagawa
numbers and the group `E.sha`.

## 2. OpenAI's statements

Source: [openai/math](https://github.com/openai/math) at commit `25d68c07` (20 December 2026),
directory `lean/`, Lean 4.34.1 with Mathlib at `d13f23b7`. The release pairs each final theorem
with a challenge file for the comparator tool; the challenge file fixes the statement.

| Clause | Declaration | Challenge file | Statement |
|---|---|---|---|
| R | `WeierstrassCurve.Affine.Rat.weakBSD` | `ComparatorChallenges/BSD.lean` | `NumberField.WeakBSD E` for every elliptic `E : Affine ℚ` |
| S | `WeierstrassCurve.Affine.Rat.finite_tateShafarevich` | `ComparatorChallenges/ShaFiniteness.lean` | `Finite E.tateShafarevich` for every elliptic `E : Affine ℚ` |
| S, general | `SAV.AbVar.finite_tateShafarevich` | `ComparatorChallenges/ShaAV.lean` | the same for every abelian variety over a number field, in the release's own definition `SAV.AbVar` |

The accompanying manuscripts are *On the Birch and Swinnerton-Dyer Conjecture for elliptic
curves over ℚ* and *Finiteness of Tate–Shafarevich groups of abelian varieties over number
fields*, both dated 19 December 2026. The release's guide `lean/docs/386.md` gives the scope of
the Lean, and adds that for each prime p the p-primary Selmer corank is proved equal to the
Mordell–Weil rank.

**The statements are textually those of formal-conjectures.** The definitions in the first two
challenge files (`HasMeromorphicContinuation`, `WeakBSD`, `galoisRepresentation`,
`tateShafarevich`) have the same bodies as the restatements in `BSDBridge/Statements.lean`.
They differ in namespace, in explicit universe annotations, and in the proofs of the two
monoid-homomorphism fields of `galoisRepresentation`, which do not affect the definition. The
challenge file `ShaFiniteness.lean` carries its own copy of
`ContinuousCohomology.tateShafarevich`; `Statements.lean` uses Mathlib's, whose body is the
same. The L-series in both is Mathlib's `WeierstrassCurve.LSeries`, and the Mathlib file
defining it, `Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean`, is byte-identical at
the two Mathlib revisions. The other Mathlib definitions the statements elaborate against were
not compared between the revisions: continuous cohomology, the absolute Galois group, the
completions, the group law on points, `Meromorphic`, `meromorphicOrderAt`, `Module.finrank`
and `IsElliptic`.

**Two internal statements matter for what follows.** Neither is a comparator statement.

* `OAI.NumberTheory.BSD.MainStatement`, proved as `RADCOM.main`: every elliptic curve over ℚ
  has a unique entire function with the Euler product of the curve for Re s > 3/2, and its
  order at 1 is the rank. The entire continuation is therefore part of the proof of clause R,
  while the comparator statement records only a meromorphic one.
* `OAI.NumberTheory.RankCircuits.XL.Modularity`, proved as `RankCircuits.LT.modularity`:
  described in its docstring as a weight-two cusp form on some Γ₀(N) whose q-expansion matches
  the Euler product at every prime.

**Clause L over ℚ is not in OpenAI's Lean.** The index `lean/formalization.yaml` lists no
declaration for a leading coefficient over ℚ. (Over global function fields the release states
the full formula, with comparator challenge `FunctionFieldBSD.lean`.) The release's summary of
the rank manuscript says that the rank equality leaves the leading coefficient undetermined in
general, and points to an earlier manuscript, *Exact Birch–Swinnerton-Dyer Formula from Low
Selmer Corank* (7 October 2026 edition), for the full formula in Selmer coranks zero and one;
that manuscript has no Lean counterpart.

## 3. What is proved here

Every item is in Lean and depends only on `propext`, `Classical.choice` and `Quot.sound`
(section 7 lists what was audited).

**3.0 A registered result.** The entry
[PALOMAR-2026-12-16-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000006&version=1) of the Palomar registry, *Tunnell's congruent-number
criterion (n ≡ 3 mod 8) and explicit quaternary theta and Gram-count identities at levels 32
and 37*, was registered on 16 December 2026 from the companion repository
[morley-smith-formal](https://github.com/rmorleysmith/morley-smith-formal) at commit
`3960bf62`. Its nine theorems (`TunnellBochererBSD/Challenge.lean`) passed the registry's
verification run on 13 December 2026 against the comparator challenge, with the kernels
`con-ron` and `nanoda` and the three standard axioms. With no hypotheses they include the
central value ratio and the ternary vanishing criterion for the congruent number curves E_n
with squarefree n ≡ 3 (mod 8), and the rank clause for E₁ : y² = x³ − x; Tunnell's criterion
for those n is derived from the rank clause for E_n alone. The work of 3.3a extends the central
value formula to every squarefree n.

**3.1 Bridges between the three vocabularies.** `BSDBridge/`.

| Declaration | Statement |
|---|---|
| `tateShafarevichEquivSha` | for an elliptic curve over any number field, the formal-conjectures group `tateShafarevich` is canonically isomorphic to Tau Ceti's `E.sha` |
| `finite_tateShafarevich_iff_finite_sha` | one is finite exactly when the other is |
| `bsdQuotient_eq` | over ℚ, with Ш finite, the two Birch–Swinnerton-Dyer quotients agree (period, regulator, Tamagawa product, torsion, discriminant) |
| `weakBSD_iff_analyticOrderAt_eq_finrank` | given an entire continuation, `WeakBSD` is Tau Ceti's rank clause |
| `strongBSD_iff_birchSwinnertonDyer_and_finite_sha` | given an entire continuation, `StrongBSD E ↔ E.BirchSwinnertonDyer ∧ Finite E.sha` |

**3.2 All three clauses for twenty-five curves.** `StrongBSD` with no hypotheses for 11a1–3,
17a1–4, 19a1–3, 37b1, 67a1, 73a1–2, 89b1–2, 109a1, 113a1–2, 139a1, 179a1, 233a1–2 and
353a1–2 (`strongBSD_curve11a1`, `strongBSD_conductor_11_17_19`, `strongBSD_curve37b1`, and the
`Level*/StrongBSD*.lean` files). Labels are Cremona's; Tau Ceti's `curve11a2` is Cremona's
11a1. The prime-level rule `strongBSD_of_primeLevelCertificate` derives the statement for a
curve of prime conductor from a finite certificate, and gives second proofs for 73a1, 109a1
and 113a1.

**3.3 Clause R at ranks zero, one and two.** `WeakBSD` with no hypotheses for 27a3, 32a2 and
288a1 (rank 0), 37a1 (rank 1) and 389a1 (rank 2), in
[`BSDBridge/WeakBSDCurves.lean`](../tau-track/TauTrack/BSDBridge/WeakBSDCurves.lean).

**3.3a Tunnell's formula for every squarefree n.** For the congruent number curve
E_n : y² = x³ − n²x, `L_congruentCurve_one_eq_tunnellCoeff` gives
L(E_n, 1) = c(n)² · ϖ / (κ(n) √n) with Tunnell's coefficient c(n), the lemniscate constant ϖ
and κ(n) = 4 or 2 for n odd or even, with no hypotheses
(J. Tunnell, *A classical Diophantine problem and modular forms of weight 3/2*, 1983; account
[`TUNNELL-ALL-N.md`](TUNNELL-ALL-N.md)). The criterion itself,
`tunnell_congruent_number_iff_of_rankClause_all`, takes clause R for E_n as a hypothesis.

**3.4 Four infinite families.** Let E be one of 17a1, 73a1, 89b1, 113a1, of prime level N, let
q ≡ 3 (mod 4) be a prime with N inert in ℚ(√−q), and let W be the twist of E by −q. The
theorems `odd_twist17`, `odd_twist73`, `odd_twist89` and `odd_twist113` of
[`Corners/InertTwists/OddBSD.lean`](../tau-track/TauTrack/Corners/InertTwists/OddBSD.lean)
give, for every such q and with no bound on q:

* clause R: `WeakBSD W` and rank 0, so that L(W, 1) ≠ 0;
* the factors of the quotient other than #Ш: #W(ℚ)_tors = 2, ∏ c_p = 4 (Tau Ceti's Tamagawa
  product) and Ш(W)[2] = 0, together with the surjectivity of the odd Galois images
  (`FullOddImage`) that the Selmer form below uses;
* `FamilyData.strong_iff_card`: `StrongBSD W ↔ #Ш(W) = (A/2)²`, where A is the amplitude of a
  ternary theta series on the definite quaternion lattices of level N, an explicit integer
  with A ≡ 2 (mod 4);
* `FamilyData.strong_iff_selmer`: the same as a condition on the order of one Selmer group at
  each odd prime.

The central value enters through Gross's formula (B. Gross, *Heights and the special values of
L-series*, 1987), proved here for every inert fundamental discriminant
(`gross_formula_17_all` and its analogues). The account is
[`INERT-TWISTS.md`](INERT-TWISTS.md).

Clause S is proved for every member of each family. The theorems `nonvanishing17`,
`nonvanishing73`, `nonvanishing89` and `nonvanishing113` of
[`Corners/InertTwists/FourNonvanishing.lean`](../tau-track/TauTrack/Corners/InertTwists/FourNonvanishing.lean)
give a `TraceResult` for every such q, and its field `finite` is `Finite W.sha`. From it
`TraceResult.linear_level` gives an odd integer b, half the coordinate of a Heegner trace over
an auxiliary imaginary quadratic field, such that #Ш(W) divides b² and the exponent of Ш(W)
divides b. The comparison of b with A/2 is not proved: `TraceResult.gross_level` gives
#Ш(W) ∣ (A/2)² from the hypothesis that 2 · (A/2) lies in the lattice generated by the trace
coordinates, and `TraceResult.strong_of_singletons` gives `StrongBSD W` from that comparison
together with first Kolyvagin derivatives at the primes dividing A/2. (The theorem
`simultaneous_finite_sha` is the statement for one q in all four families at once.)

**3.5 The conjecture.**
[`GrossZagier/SiegelMetaplecticBSD.lean`](../tau-track/TauTrack/GrossZagier/SiegelMetaplecticBSD.lean)
attaches to a curve a datum (level, cusp form, automorphic order `r_aut`, leading invariant
`Q_aut`) and states `SiegelMetaplecticTateEquivalenceConjecture`: every curve has a datum that
matches Tate's invariants. `matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha` proves
that matching is equivalent to `E.BirchSwinnertonDyer ∧ Finite E.sha`, and `matches_iff_strong`
that it is equivalent to `StrongBSD`.

## 4. The gaps, and where each is addressed

| Gap in this workshop | Addressed in OpenAI's release | After combining |
|---|---|---|
| Clause R for every curve. Here: five curves, the twenty-five of 3.2, and the families of 3.4. | `WeierstrassCurve.Affine.Rat.weakBSD`, Lean. | Clause R is no longer a separate hypothesis in any statement of section 3. |
| Clause R for the congruent number curves, the hypothesis of Tunnell's criterion in 3.3a. | The same declaration. | Tunnell's criterion decides every squarefree n (5.4). |
| Clause S for every curve. Here: the twenty-five curves, every member of the four families, and otherwise a hypothesis. | `WeierstrassCurve.Affine.Rat.finite_tateShafarevich`, Lean. | Finite for every curve, and through `tateShafarevichEquivSha` finite for Tau Ceti's `E.sha` as well. |
| An entire continuation for every curve. Here: one curve at a time, from a q-expansion certificate. | Inside the proof of clause R (`MainStatement`); not a comparator statement. | Available as an internal statement of OpenAI's development; the conversion to Tau Ceti's `LSeries.IsContinuationOn` is not written. |
| Clause L for every curve. Here: twenty-five curves; in the families, equivalent to #Ш = (A/2)². | Not in Lean over ℚ. A manuscript for Selmer corank at most one (October 2026). | Open in Lean. Section 5.3 gives what the manuscript implies in the families if it is correct. |
| The bound #Ш(W) ∣ (A/2)² in the families. Here: #Ш(W) ∣ b² for an odd Heegner trace coordinate b; the comparison of b with A/2 is a hypothesis of `TraceResult.gross_level`. | Not addressed in Lean. | Open in Lean. |
| The structure of Ш as a module over the class group ring ([`THETA-MODULE.md`](THETA-MODULE.md), a conjecture with computed cases). | Not addressed. | Open. |
| A datum for every curve (the realization statement), and the leading term in rank at least two. | Not addressed. The rank manuscript leaves the leading coefficient undetermined in general. | Open. |

| Gap in OpenAI's Lean | Addressed here |
|---|---|
| Clause S is stated for the formal-conjectures group; Tau Ceti's Birch–Swinnerton-Dyer statement uses `E.sha`. | `tateShafarevichEquivSha` identifies the two groups over every number field. |
| No statement of clause L over ℚ. | The full statement `StrongBSD` is proved for twenty-five curves, and `bsdQuotient_eq` identifies the two quotients for every curve over ℚ with Ш finite. |
| No explicit values. | In the families, L(W, 1) and every factor of the quotient except #Ш are evaluated, so clause L is one equation between integers. |
| No link from R and S to the full statement. | Section 5. |

## 5. The combined statements

The theorems of this section are in
[`BSDReduction/LeadingTerm.lean`](../tau-track/TauTrack/BSDReduction/LeadingTerm.lean) and
[`BSDReduction/CongruentNumbers.lean`](../tau-track/TauTrack/BSDReduction/CongruentNumbers.lean).
They are implications. The hypotheses are clauses R and S for the curve in question, given by
the same definition texts as the two comparator statements of section 2 (up to namespace, the
curve written as `E.toAffine`, and universe annotations) and elaborated against this
workshop's Mathlib revision. No theorem asserts them. Write

* `RankStatement` for clause R for every elliptic curve over ℚ,
* `ShaFinitenessStatement` for clause S for every elliptic curve over ℚ,
* `ContinuationStatement` for an entire continuation of every L-series,
* `LeadingTerm E` for clause L alone.

**5.1 Every curve.**

| Theorem | Statement |
|---|---|
| `strongBSD_iff_leadingTerm` | given R and S for E, `StrongBSD E ↔ LeadingTerm E` |
| `birchSwinnertonDyer_iff_leadingTerm` | given also an entire continuation, `E.BirchSwinnertonDyer ↔ LeadingTerm E` |
| `strongBSD_forall_iff_leadingTerm` | under `RankStatement` and `ShaFinitenessStatement`, strong BSD for every curve is clause L for every curve |
| `birchSwinnertonDyerConjecture_iff_leadingTerm` | under the three statements, `TauCeti.BirchSwinnertonDyerConjecture` is clause L for every curve |
| `finite_sha` | clause S gives `Finite E.sha` |
| `clauses_curve11a1` | the three clauses hold for 11a1, so the reductions are not vacuous |

**5.2 The conjecture of this workshop.**

| Theorem | Statement |
|---|---|
| `r_aut_eq_finrank` | given R, the automorphic order of a datum is the Mordell–Weil rank |
| `matchesTateBSD_iff_Q_aut` | given R and S, a datum matches Tate's invariants exactly when `Q_aut` is the Birch–Swinnerton-Dyer quotient |
| `tateEquivalence_iff_Q_aut` | under `RankStatement` and `ShaFinitenessStatement`, the conjecture holds exactly when every curve has a datum with `Q_aut` equal to the quotient |

With R and S granted, the conjecture is therefore one identity of real numbers for each curve:
the automorphic leading invariant equals Ω · Reg · #Ш · ∏ c_p / #tors².

**5.3 The four families.**

| Theorem | Statement |
|---|---|
| `familyData_sha` | given S for W, the group Ш(W) is finite of odd order, and `StrongBSD W ↔ #Ш(W) = (A/2)²` |
| `familyData_leadingTerm_iff` | given S for W, `LeadingTerm W ↔ #Ш(W) = (A/2)²` |

Clauses R and S are both theorems in these families (3.4), so in them these statements hold
without hypotheses; they are stated with S as a hypothesis because they apply to any curve
carrying `FamilyData`. For every prime q ≡ 3 (mod 4) with
N inert, the strong statement for W is the single equation #Ш(W) = (A/2)² between a finite odd
group order and an explicit square.

The abstract of the October manuscript states the full formula for every elliptic curve over ℚ
whose ℓ-power Selmer group has corank zero or one at some prime ℓ, with no further condition on
reduction, torsion, isogenies or Galois images. In these families the rank is 0 and Ш(W)[2] = 0
(3.4), so the 2-power Selmer group is trivial and that hypothesis holds at ℓ = 2, without S.
The manuscript was not read beyond its abstract. If it is correct, combining it with the
evaluation of 3.4 gives #Ш(W) = (A/2)² for every such q: the order of Ш read from a
ternary theta series. At level 17
and q > 3 the amplitude is A/2 = 4x − h, where h is the class number of ℚ(√−q) and x is the
number of ideal classes whose optimal embeddings land in the maximal order with six units, so
the order of Ш would be (4x − h)². This consequence rests on a manuscript with no Lean
counterpart and is not a theorem here.

A second route to the same equation uses theorems on the Iwasawa main conjecture in place of
the manuscript, and is carried out in
[`tau-track/TauTrack/External`](../tau-track/TauTrack/External/README.md). Four statements from
the literature are written there as Lean propositions about every elliptic curve over ℚ that
meets their hypotheses: Kato's bound, the formula at a good ordinary prime (Skinner–Urban), at
a supersingular prime for a twist and at a prime dividing the twist
(Burungale–Skinner–Tian–Wan, a preprint; Banwait–Huang). With these four as hypotheses, and for
every member W with q ≥ 5 at which E is ordinary, #Ш(W) divides (A/2)², the quotient is a power
of N, and #Ш(W) = (A/2)² with strong BSD for W when N ∤ A/2 (`criterion17`, `criterion73`,
`criterion89`, `criterion113`). The hypotheses of the four statements are checked for W in
Lean. No lower bound at the prime N is among the sources read, so the case N ∣ A/2 stays open.

**5.4 Congruent numbers.**

| Theorem | Statement |
|---|---|
| `isCongruentNumber_iff_tunnellCoeff` | under `RankStatement`, a squarefree n ≥ 1 is a congruent number exactly when c(n) = 0 |
| `isCongruentNumber_of_mod8` | under `RankStatement`, every squarefree n ≡ 5, 6, 7 (mod 8) is a congruent number |

The central value formula of 3.3a carries no hypothesis, so clause R for the curves E_n is the
only input: Tunnell's criterion then decides the congruent number problem for every squarefree
n by counting representations by two ternary quadratic forms.

## 6. What the combination does not reach

* **One kernel.** OpenAI's development is pinned to Lean 4.34.1 and Mathlib `d13f23b7`; this
  workshop to Lean 4.37.0-rc1, Mathlib `31ce06ea` and Tau Ceti `0ebf08ec`. The two cannot be
  imported into one build. The combination above is at the level of statements: the hypotheses
  of section 5 have the definition texts of the conclusions of section 2. A single development
  needs one side ported to the other's revision.
* **Clause L in general**, and in particular in rank at least two.
* **The exact order of Ш in Lean**, even in rank zero, outside the twenty-five curves.
* **The structure of Ш**, beyond its order.
* **The realization statement**: a datum, with its tower witness, for every curve.

## 7. Verification status

**This workshop.** The Lean in `tau-track/` is built locally; the repository's continuous
integration builds `Workshop/` only. The entry of 3.0 is registered with a comparator
challenge; the theorems of 3.1 to 3.5 are not. On 20 December 2026 an axiom audit (`#print axioms`) was run on 70
declarations. Sixty-seven were audited against compiled outputs of the same sources: the
theorems for the 23 curves of 3.2 other than 353a1 and 353a2 (those of `BSDBridge/`,
`Linkups/`, `IsogenyBSD/`, `HeegnerDenom/` and the `Level*/StrongBSD*.lean` files), the
bridges of 3.1, the five curves and the Tunnell theorems of 3.3, the family theorems and the
four Gross formulas of 3.4, the equivalences of 3.5 and the 16 theorems of the two
`BSDReduction` files. The theorems for 353a1 and 353a2 and the prime-level rule were audited
against compiled outputs of an earlier commit, whose Lean sources differ from the current ones
in the `private` modifier of twenty declarations in two files. Each of the 70 depends on
`propext`, `Classical.choice` and `Quot.sound` only. The two `BSDReduction` files were checked
by elaborating them against the compiled outputs, not by a full build. The same day eight
further declarations of 3.4 were audited in the same way, with the same result: the four
`nonvanishing` theorems, `TraceResult.linear_level`, `TraceResult.gross_level`,
`TraceResult.strong_of_singletons` and `simultaneous_finite_sha`.

**OpenAI's release.** The statements of section 2 were read at the commit named there. The
repository's comparator configurations permit the same three axioms and set
`"enable_nanoda": false`, and its workflows contain no build. The proofs were not built or
replayed for this document. They have been replayed independently. A. Sutherland's page
[Lean exports of OpenAI's proofs of weak BSD and related results](https://math.mit.edu/~drew/openai-bsd/)
reports that at this commit the three theorems of section 2, with two others, pass the
comparator and four further kernels (Lean's paranoid checker, `nanoda`, `con-leche` and
`con-ron`) on exported proofs: 40 checks of 40, completed by 04:57 UTC on 20 December 2026.
The page also records that the weak BSD statement is word for word that of
formal-conjectures. A second build of the BSD export, by J. McCarthy, has the same hash (Lean
Zulip, #general, "New openAI results"). The manuscripts were not checked beyond the release's
own summaries of them.

Clauses R and S for every curve are therefore theorems of Lean at OpenAI's revision. They are
not theorems of this workshop's build, for the reason given in section 6, and the statements
of section 5 take them as hypotheses.
