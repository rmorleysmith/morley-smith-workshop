# S79: Heegner points, Gross–Zagier and Kolyvagin (plan, 8 Dec 2026)

The owner, 8 Dec 2026, after lanes D and E reached the edge of BSD for 37a1 and 11a1 (STRUCTURES 1.184, 1.186):
attempt Kolyvagin and Gross–Zagier, partly because what we build on the way may be worth upstreaming. This page
is the construction sheet: the targets, the objects and how they interact, what the libraries already hold (with
the listing), what is missing, and the order of attack. Lanes D and E run it after their current rounds.

## 1. Targets

| | Target | Where it stands |
|---|---|---|
| T1 | BSD for 11a1 with no inputs | 1.186: only `Ш(11a1)[3] = 0` and `Ш(11a1)[p] = 0` for `p ≥ 7` remain |
| T2 | the leading-coefficient clause of BSD for 37a1 | rank clause unconditional (1.184); the leading coefficient needs `L′(E, 1) = Ω·Reg·#Ш` |
| T3 | Kolyvagin's theorem for Heegner-type Euler systems, stated abstractly | TauCeti has the derivative operators, local duality, Chebotarev, ring class fields; the theorem itself is absent |
| T4 | the Gross–Zagier formula for one pair `(E, K)` at prime level | TauCeti has `Q_{s−1}` in Gross–Zagier's normalisation and canonical heights; the formula is absent |

T1 needs T3 together with Heegner points for one field `K`. T2 needs T4 and T3 together. T3 and T4, stated for
general prime level, are the parts most likely to be worth upstreaming.

## 2. Objects and how they interact

- **Heegner forms and CM points.**
  - Binary forms `[a, b, c]` with `N ∣ a` and `b² − 4ac = D`, with `D` a fundamental discriminant in which every
    prime dividing `N` splits; their roots `τ_Q` are the Heegner points of `X₀(N)`.
  - These are the lattice points of the ternary quadratic space of binary forms on the level set `Δ = D`. This is
    our central object, the null cone and its level sets, read at level `N`.
  - `Pic(O_D)` acts by composition, and the Atkin–Lehner involution `w_N` acts by `b ↦ −b`.
- **The parametrizations.**
  - Row 12 of ROUTES: Fricke's functions make `X₀(11) → 11a1` explicit (`modularParametrization11`).
  - 1.184: four theta series of the genus of level 37 make `X₀(37) → 37a1` explicit (`X0ThirtySevenCurve`).
  - A Heegner point on `E` is the image of `τ_Q`; `y_K` is its trace from the Hilbert class field to `K`, and for
    class number one it is the image itself.
- **The points already in the corpus.** S48 (`S48/HeegnerPoints.lean`, `S48/HeegnerInfiniteOrder.lean`): points
  `P_D` on 11a1 for `D = −7, −8, −19, −43`, the minus parts on the twists, and infinite order of the twist points
  (TauCeti's two-prime certificate). That `P_D` is the image of `τ_D` is only `[script]` there.
- **Singular moduli.**
  - TauCeti identifies `Pic(O)`, `Gal(H_O/K)` and the homothety classes of CM lattices
    (`BinaryQuadraticForm/ComplexMultiplication.lean`), with Hilbert class polynomials and rigorous enclosures of
    `j` at CM points (`ClassNumberOne/SingularValue.lean`).
  - Our corpus has Chowla–Selberg at Heegner points (`S73/ChowlaSelbergHeegner.lean`).
- **The analytic side of Gross–Zagier.**
  - The Rankin–Selberg convolution of `f` with the weight-one theta series of the ideal classes of `K`, and the
    derivative at the centre of an Eisenstein series of weight one, projected holomorphically to weight 2.
  - Corpus: theta series of ideal classes (`Hub/`, the central object over `ℚ(i)`), Rankin–Selberg (S69),
    unfolding on `𝒟` (lane B: `LiftUnfold`, `LiftAdjoint`).
  - TauCeti: `Complex.legendreQ` (Heine's integral, Gross–Zagier's normalisation of the Green function), Hecke
    characters, theta series.
- **The height side of Gross–Zagier.**
  - TauCeti: the canonical height and the Néron–Tate pairing (`CanonicalHeight/{Basic, Limit, Isogeny,
    Rational}`), the regulator (`MordellWeil/Regulator`).
  - The archimedean local height is the Green function at CM points.
  - At a prime `p` inert in `K`, the finite height is an intersection count of supersingular reductions, read
    through the quaternion algebra ramified at `p` and `∞`.
  - Corpus: Brandt matrices at 389 (`BSDLadder/Newform389Brandt.lean`), the quaternary lattices of level 37
    (`X0ThirtySevenCurve`), supersingular formal groups (lane A, 1.185), the Cartier operator and the Hasse
    invariant (lane E, 1.177, 1.181).
- **Gross's formula at prime level (the definite twin).**
  - When `N` is inert in `K`, rather than split, `O_D` embeds in the maximal orders of `B_{N,∞}`. The Gross points
    give `L(f, 1)·L(f ⊗ χ_D, 1) = (explicit constant)·⟨c_D, f⟩²` (Gross 1987, `[memory]`).
  - This is finite linear algebra on the supersingular module: theta series of quaternary lattices and Brandt
    matrices, which the corpus already uses.
  - It does not choose Kolyvagin's `K`, which needs `N` split. Its value is that its Brandt matrices are those of
    G2's finite heights, and it is a complete classical theorem reachable early. With lane B's Kohnen–Zagier it
    is the bridge to Gross–Kohnen–Zagier at weight `3/2`.
- **Choosing `K`.**
  - For 11a1 (rank 0), `y_K` has infinite order exactly when the twist `E^D` has positive rank. S48 already proves
    this for `D = −7, −8, −19, −43`, so H1 is all that is missing.
  - For 37a1 (rank 1), `E(K)` has rank one when `L(E^D, 1) ≠ 0`, which is decided exactly by modular symbols, as
    for `L(f, 1) = Ω/5` at 11.
  - 11 and 37 both split in `ℚ(√−7)`. 37 also splits in `ℚ(i)`, which ties G to the corpus's ideal sums over
    `ℤ[i]`.
- **Kolyvagin's Euler system.**
  - Heegner points `y_n ∈ E(K[n])` over ring class fields, with `Tr_{K[nℓ]/K[n]} y_{nℓ} = a_ℓ y_n` and
    `y_{nℓ} ≡ Frob_λ(y_n)` mod `λ`.
  - Derivative classes `P_n = D_n y_n` give classes in `H¹(K, E[p])` with prescribed local behaviour.
  - Local Tate duality at the Kolyvagin primes and Chebotarev then bound `Sel_p(E/K)`.
  - TauCeti: `KolyvaginDerivative` (with `(σ − 1)D_r = (m_q − N_q)D_{r/q}`), ring class fields from global class
    field theory (`ClassFields/RingClass/Field.lean`), local Tate duality (`ClassFieldTheory/Local/Duality/`),
    Chebotarev in prime-number-theorem form (`NumberTheory/Chebotarev/`), Mazur–Rubin Selmer structures
    (`ContCohomology/SelmerStructure`).
- **Large image.** Kolyvagin needs `ρ̄_{E,p}` surjective, or nearly so, for every `p` in range.
  - For semistable `E` and `p ∤ N`, a reducible `ρ̄_p` has characters `1` and `ω`. The characters are unramified
    at `N`, because the reduction there is multiplicative, and at `p` they are fixed by the finite flat group
    scheme; this is lane A's Fontaine–Laffaille and Serre `ω` (1.148, 1.179, 1.185). Since `ℚ` has no unramified
    extensions, the characters are then `1` and `ω`.
  - Hence `a_ℓ ≡ 1 + ℓ (mod p)` for every `ℓ ∤ Np`. For 11a1, `a₂ = −2` leaves only `p = 5`. For 37a1, `a₂ = −2`
    and `a₃ = −3` leave no `p`.
  - Multiplicative reduction at `N` with `p ∤ ord_N(Δ)` puts a transvection in the image (the Tate curve, lane E's
    Tamagawa work), so irreducible implies surjective.
  - These are finite checks for each curve, by our own route.

## 3. What the libraries hold (listed 8 Dec 2026)

- **Our corpus** (tau-track, docs; morley-smith-formal at `origin/main` by `git grep`):
  - S48's Heegner points on 11a1 and their twists;
  - S73's Chowla–Selberg at Heegner points;
  - Newform389Brandt;
  - X0ThirtySevenCurve;
  - `TauTrack/BirchSwinnertonDyer/EulerSystemPieces` in morley-smith-formal (cyclotomic norm relation and
    Kolyvagin's identity, restated from TauCeti).
- **TauCeti**:
  - `KolyvaginDerivative`;
  - `CanonicalHeight/*` (the `Rational.lean` header names Gross–Zagier, after Cai–Shu–Tian);
  - `Legendre/SecondKind`;
  - global class field theory with ring class fields;
  - local Tate duality;
  - Chebotarev;
  - the CM lattice dictionary and Hilbert class polynomials;
  - class number one (Heegner–Stark).

  It has no Heegner points as CM points on `X₀(N)`, no Shimura reciprocity (the main theorem of complex
  multiplication), no Poitou–Tate global duality as a theorem (only references), no Euler system theorem for
  Heegner points, and no Gross–Zagier formula. The grep counts were: Heegner 14 files (all class number one or
  genus theory), Kolyvagin 16 (operators and Selmer-structure comments), `Gross.Zagier` 4,
  `Poitou` 6 (comments), `shimuraReciprocity` 0.
- **Mathlib**: the naive height on elliptic curves (`Mathlib/NumberTheory/Height/EllipticCurve.lean`), Selmer
  groups of Dedekind domains, Dirichlet density. Octo found nothing nearer for Heegner, Gross–Zagier, Kolyvagin,
  ring class fields, Chebotarev, Brandt matrices or holomorphic projection.
- **Elsewhere** (existence only; nothing is ported):
  - DeepMind formal-papers (PaperLib) has `ModularForms/GrossZagierProjection.lean` and Kolyvagin-derivative
    files under Iwasawa theory and Kato's Euler system. Its megatheorems are axioms.
  - AxiomMath `erh-totally-real` has cyclotomic Kolyvagin derivative cocycles.
  - AxiomMath Stacks, Weil and CFSG had no hits.

## 4. Stages

**H. Heegner points as images of CM points (shared by D and E).**
- **H1.** For `N = 11, 37` and a chosen `K` of class number one in which `N` splits, prove that `y_K` is the image
  of `τ_Q` under the explicit parametrization.
  - Route: the parametrization's `x`-coordinate is a rational function of `j` of degree `[SL₂(ℤ) : Γ₀(N)]`
    (Sturm).
  - `j(τ_Q)` is the singular modulus, by TauCeti's enclosure technique.
  - A rigorous enclosure of `x(τ_Q)` then picks out the right root.
  - This turns S48's `[script]` into a theorem.
- **H2.** The points over ring class fields `K[n]`, and their relations: the trace relation from the Hecke
  correspondence `T_ℓ` acting on CM lattices (`ℓ + 1` sublattices of index `ℓ`), and the Frobenius congruence.
  - The missing classical input is Shimura reciprocity for `j` and for the parametrization's functions.
  - First attempt it our own way: the Galois action on CM lattices through TauCeti's `cmHomothetyClassEquivGal`,
    and Deuring's reduction for the congruence (lane A has supersingular reduction).
  - If a named input is unavoidable, it is Shimura reciprocity stated as a `Prop` with a witness. Ask the owner
    before settling on that.

**K. Kolyvagin (lane E).**
- **K1.** The abstract theorem, upstreamable. Given:
  - an odd prime `p`;
  - `ρ̄_p` surjective;
  - a system `y_n` with the trace and Frobenius relations;
  - `y_K ∉ pE(K)`,

  conclude that `Sel_p(E/K)` is the line spanned by `y_K`. Of its two eigenspaces under complex conjugation, the
  one containing `y_K` has rank one and the other is zero. So `Ш(E/K)[p] = 0`, and `Ш(E/ℚ)[p] = 0` for odd `p`.
  Gross's exposition, *Kolyvagin's work on modular elliptic curves* (1991) `[memory]`, is the map. The system is
  a structure carried by the theorem, not a named input.
- **K2.** Large image for 11a1 and 37a1 at every `p ≥ 3` outside the isogeny primes, by the semistable route of
  §2.
- **K3.** The index `[E(K) : ℤy_K]`.
  - Use canonical heights: a lower bound for `ĥ` on non-torsion points of the twist and the exact `ĥ(y_K)` bound
    the index.
  - Then `Ш(11a1)[p] = 0` for every `p` not dividing it. This covers `p = 3` too, so the 3-descent sheet of round
    10 becomes a cross-check.

**G. Gross–Zagier (lane D).**
- **G0.** Gross's formula at prime level, the definite twin (`N` inert in `K`). It needs only Gross points, Brandt
  matrices and the supersingular module. Prove it at 11 and 37, and decide `L(E^D, 1) ≠ 0` for 37a1's chosen `K`
  by modular symbols.
- **G1.** The analytic kernel: the coefficients of the holomorphic projection of `θ_K·E′_K` at level `N`, as
  explicit finite sums of logarithms and of `Q_{s−1}` values.
- **G2.** Heights: the local decomposition of `⟨y_K, T_m y_K⟩`. At `∞`, Green functions at CM points
  (`legendreQ`). At `p`, supersingular intersection numbers through `B_{p,∞}`.
- **G3.** The comparison, coefficient by coefficient. Both sides are weight-2 forms of level `N`, so Sturm's bound
  leaves finitely many coefficients. The `f`-projection then gives `L′(E/K, 1) = c·ĥ(y_K)`.
- **G4.** BSD for 37a1, from:
  - G3;
  - `L(E/K, s) = L(E, s)·L(E^D, s)`;
  - BSD for the rank-0 twist `E^D` (modular symbols, as for 11a1);
  - the index;
  - `Ш` from K1.

**The bridge to lane B.** Gross–Kohnen–Zagier: the Heegner divisors of all discriminants form a Jacobi form of
weight 2 and index `N`. With Kohnen–Zagier at weight `3/2` they give the heights. This is the half-integral
weight `3/2` item left open in S57.

## 5. Order and rules

- **Order.** Lane E finishes round 10, then K1 (abstract) and H1 at 11. Lane D finishes round 5, then G0 at 37
  and 11, then H1 at 37, then G1. K2 (large image) went to lane A on 8 Dec, in `TauTrack/LargeImage/`, since its
  local input is lane A's 1.191. H2 is attacked by whichever lane reaches it first; the main session
  coordinates so that two lanes never write the same file.
- **Rules.**
  - Our own constructions; PaperLib is never ported.
  - Named inputs must not contain their conclusion, must be true, and each gets a witness lemma.
  - No wall is declared without asking the owner.
  - Lane folders: `TauTrack/Heegner/` for H, `TauTrack/Kolyvagin/` for K, `TauTrack/GrossZagier/` for G.
  - Numerics are exact; enclosures are rigorous.
- **Noteworthy results** are reported to the owner on their own, so that the presentation can be discussed first.
  The likely ones are T3, G0, T4 and T1/T2.

## 6. Progress

- **8 Dec 2026, lane E: stage 0 and H1 at 11 (STRUCTURES 1.196).** `E(ℚ₃)[3] = E(ℚ₁₁)[3] = 0` for 11a1
  (`Kolyvagin/LocalTorsion11`, on a generic `Kolyvagin/LocalTorsion`). The Heegner point of `[11, 9, 2]` is S48's
  `P_{−7}` (`Heegner/Level11`), with no enclosure: the route in §4 H1 was replaced by the automorphy factors of `η²`
  and `E₄` at the CM point, three Sturm identities on `Γ₀(11)` and an elimination certificate over `ℚ(√−7)`, since
  TauCeti's singular values cover `|D| = 3, 11, 19, 43, 67, 163` only. Generic Heegner forms for lane D in
  `Heegner/CMPoints`. Next for lane E: the K1 sheet.
- **8 Dec 2026, lane D: G0(a) at 37 and 11 (STRUCTURES 1.198, `624eb3c`).** Brandt matrices from theta series for
  every `m`, optimal embeddings as vectors of Gross's ternary forms (generic `GrossZagier/Embeddings`), and Gross's
  height form split in the Hecke eigenbasis, with `m_D` tabulated; the `37a1` part vanishes because `R₂ ≅ R₃`.
  G0(b), the analytic identity, is open. Decided by the main session: route 1 (Gross's Rankin–Selberg proof) goes
  with G1; route 2 (twisted modular symbols, D by D) runs during H1 at 37, for the discriminants H1 and G4 need.
- **8 Dec 2026, lane A: K2 item 1 (STRUCTURES 1.200).** Serre's irreducibility criterion for semistable `E/ℚ` in
  Lean (`LargeImage/Semistable`): a stable line in `E[p]`, `p` odd, has character `1` or `ω`, so
  `a_ℓ ≡ 1 + ℓ (mod p)`. Next for lane A: the transvection and `GL₂(𝔽_p)`, then 11a1 and 37a1.
- **8 Dec 2026, lane A: K2 items 2–3 (STRUCTURES 1.203).** `ρ̄_{E,p}` is onto `GL(E[p])` for semistable `E/ℚ` and odd
  `p`, given a good `ℓ ≠ p` with `a_ℓ ≢ 1 + ℓ` and a multiplicative `r` with `p ∤ v_r(Δ)`; `r = p` is allowed, by a
  coboundary argument on wild inertia. Corollaries: 11a1 for every odd `p ≠ 5`, 37a1 for every odd `p`, each also
  as "every additive automorphism of `E[p]` is Galois" (`exists_gal_eq_addEquiv_*`). K2 is done for odd `p` over
  `ℚ`. Next for lane A: the restriction to `G_K` (`K ≠ ℚ(√p*)`), and the bridge to TauCeti's `TorsionCoeff` form
  of K1's hypothesis for 11a1 at `p = 3` (`K = ℚ(√−7)`), `p = 7` (`D = −8`) and 37a1.
- **8 Dec 2026, lane E: K1 sheet (`docs/CS-KOLYVAGIN-K1.md`).** Two layers: Layer A, a Kolyvagin system of depth
  two (`n ∈ {1, ℓ, ℓ₁ℓ₂}`) bounds `Sel_p(E/K)`, using TauCeti's global reciprocity, local duality and Kummer
  isotropy (no Poitou–Tate); Layer B, a Heegner system (S1)–(S5) gives such a system. K1 has no named input.
  Decided by the main session: K1 takes `p` inert in `K`, which makes the local condition at `p` free; Mazur's lemma
  on unramified extensions (N1), needed only for `p` split, is to be built later rather than assumed. For 11a1:
  `p = 3` with `K = ℚ(√−7)`; `p = 7` with `D = −8`.
- **8 Dec 2026, lane E: K1 Layer A without step C (STRUCTURES 1.205).** The abstract bound `Sel = k·κ₁`
  (`KolyvaginArgument.sel_eq_span`); the local step, `(H¹(K_λ, E[p]), H¹_ur)` a Lagrangian involution under
  `Gal(K_λ/ℚ_ℓ)` given the Kolyvagin-prime conditions; localization commuting with the action; reciprocity on a
  finite set; and from a surjective `ρ̄_p`, squares realised in `G_K`, hence Sah's `−1`, irreducibility, Schur and
  the joint image. Left for Layer A: step C (global-to-local Frobenius, `Φ²` a Frobenius of `K_λ`, inertia
  trivial, eigenvalues, the field cut out by two classes, infinitely many primes) and the assembly. Decided by the
  main session: `ℚ_ℓ` as TauCeti's `adicCompletion` (for the decomposition-group lemmas); complex conjugation as a
  parameter `τ` with its three properties as hypotheses, the witness lemma from lane A's `det_galRep`. Lane A
  provides the `TorsionCoeff` form of `ρ̄_p` onto for 11a1 and 37a1, and the restriction-to-`G_{K(E[p])}` injectivity
  (Sah + inflation–restriction) for C5.
- **8 Dec 2026, lane A: the K1 interface (STRUCTURES 1.206).** `ρ̄_p` onto in lane E's `RhoBarSurjective` form for
  11a1 (odd `p ≠ 5`) and 37a1 (odd `p`), and not onto for 11a1 at 5; onto over `K = ℚ(√d)` when `d` has odd
  valuation at a prime `q ≠ p`, with the instances `(ℚ(√−7), 3)` and `(ℚ(√−2), 7)` for 11a1. So K1's hypothesis
  (h2) is discharged for the planned cases. Next for lane A: C5's injectivity of restriction to `G_{K(E[p])}` and
  the complex-conjugation witness, to statements lane E fixes.
- **8 Dec 2026, lane A: step C pieces (STRUCTURES 1.207).** Restriction to `G_{K(E[p])}` is injective when some
  element acts as `−1` (C5's cohomological core), and complex conjugation through any `ℚˢ → ℂ` satisfies Theorem
  A's three hypotheses on `τ`, in lane E's exact statements. K3 for 11a1 moves to lane A, since lane E is on step C.
- **8 Dec 2026, lane D: H1 at 37 (STRUCTURES 1.211).** `τ_Q = (−17 + √−7)/74` maps to the generator `P = (0, 0)` of
  37a1 exactly; at `e₂ = (−6 + i)/37` (a zero of `φ`) the coordinates tend to `(1, −1) = −2P`. By lane E's two-law
  method with four new Sturm identities, an elimination, and a subresultant limit at the zeros of `φ`. Next for
  lane D: `L(E^D, 1) ≠ 0` for `D = −7, −4` by exact modular symbols, then G0(b) route 2.
- **8 Dec 2026, lane A: K3 for 11a1 prime by prime (STRUCTURES 1.217).** (h5) over `ℚ(√−7)` at `p = 3, 13, 17, 19`
  in the strong form `y_K ∉ pE(K) + E(K)_tors`, by the minus map to `E^{−7}(ℚ)` (torsion-free) and reduction
  certificates; `rank E(K) = rank E^{−7}(ℚ) > 0`, `E(K)_tors = ℤ/5`, `E(K)[p] = 0` for `p ≠ 5`. So K1's (h5) and
  side condition hold at `p = 3`. Open: rank ≤ 1 (from K1 at `p = 3`, or a 2-descent), the index for every `p`
  (explicit canonical heights, absent from the libraries), the `D = −8` point's identification.
  *Update (14 Dec 2026): the index is settled for every `n ≥ 3` at both points, with explicit height bounds built in
  the corpus (`Index11/HeightBound.lean`, `AllPrimes.lean`; STRUCTURES 1.256).*
- **8 Dec 2026, lane E: K1 Layer A complete (STRUCTURES 1.218).** Step C (C1–C6) and the assembly: Theorem A,
  `Sel = 𝔽_p·κ₁` from a Kolyvagin system of depth two over the Kolyvagin places away from a finite set `B₀` (bad
  places included there), with the Lagrangian involution at each Kolyvagin place and Chebotarev for the places.
  Absence listing in 1.218 (facebookresearch/atlas-lean has the derivative identity and Heegner ideals, its
  Kolyvagin node not broken down). Next for lane E: Layer B, the classes from Heegner points, and `recip₂`,
  `recip₃` from the global sum formula.
- **8 Dec 2026, lane E: Theorem B (STRUCTURES 1.221).** For TauCeti's true `p`-Selmer group, reciprocity from global
  reciprocity and Kummer isotropy (no condition on real places), and the unramified local condition at Kolyvagin
  places outside a finite set; so `Sel_p(E/K) = 𝔽_p·κ₁` from a Kolyvagin family, whose fields are only the classes'
  own properties. Layer B must supply `IsSelmerAway` at places above `N` through (h3), `E(K_v)[p] = 0`.
- **8 Dec 2026, lane D: G0(b) route 2 and the twists (STRUCTURES 1.224).** `L(37a1 ⊗ χ_D, 1) ≠ 0` for `D = −7, −4`;
  Gross's formula for 37b1 at all 23 fundamental `D ∈ [−120, 0)` with 37 inert, one constant `κ`, the vanishings at
  `m_D = 0` as theorems; Eichler's count `e₁ + 2e₂ = 2h(D)` row by row. G1 sheet `docs/CS-GROSS-ZAGIER-G1.md`: the
  route over `K = ℚ(√−7)`, a calibration script first; holomorphic projection and the weight-1 non-holomorphic
  Eisenstein series are missing everywhere (to be built, not ported). *Correction (14 Dec 2026): the weight-one Eisenstein series is in `S69/TwistFE.lean` and in `rsLambda` (`GrossZagier/RankinSelbergOne.lean`); see `docs/DEEP-RUN-PLAN-PART-2.md` §9.4.* `y_K` at `D = −4` is not needed.
- **8 Dec 2026, lane E: Layer B first part (STRUCTURES 1.225).** An abstract Heegner system (S1)–(S2) as data;
  derivative points invariant mod `p` (B2, with TauCeti's derivative operators), descent classes by an explicit
  cocycle (B4), `κ_∅ ≠ 0 ⟺ y_K ∉ pE(K)` (B8, S5 proved). Next: B5 signs, B6 local conditions, B7 singular parts, B1.
  Correction: 1.218's absence listing missed TauCeti's `KolyvaginDerivative.lean` (fixed the same day).
