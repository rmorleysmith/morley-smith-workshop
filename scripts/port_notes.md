# Module port of the closure of `TauTrack.External.Headline` — running notes

Status: complete. The closure of `Headline.lean` builds as modules (rounds 69–70), and the
entry in `TauTrack/BSDFamilies` builds on it. What follows is the record kept during the port;
every file it lists as open was resolved in a later round.

Tooling
- `scripts/port_modules.py` — mechanical conversion (the port's first commit).
- `scripts/port_fix.py DECLS_TSV LOG` — reads one round's `lake build` log and applies the fixes
  below. Run it ONCE per log (the `by rfl` rule is not idempotent). Env:
  `PORT_LAYERS=<closure --layers output>` (restricts the TauTrack index to the closure),
  `PORT_PREV_FAIL=<previous round's failing modules>` (enables the closure-gap fallback).
  `DECLS_TSV` = `name<TAB>module<TAB>def|ind|thm` for every Mathlib / Tau Ceti / core constant
  reachable from the closure, dumped by a Lean `run_cmd` over `env.header.moduleData[i].constNames`
  in a file importing every external module the closure imports (14 s, < 20 GB).
- `scripts/port_closure_gap.py [--apply] FILE..` — the modules a file saw as a plain file but no
  longer sees as a module (full transitive closure minus the public-import closure), minimised
  greedily; `--apply` adds them as private `import M` lines.

## Error classes

| class | how to recognise | fix | files (rounds 1–6) |
|---|---|---|---|
| (a) name from a formerly transitive import | `Unknown identifier/constant `X``; `Invalid field `f`: The environment does not contain `T.f`` | `public import <module declaring X>` | ~25 |
| (b) unexposed definition body | `Expected a definition with an exposed body`; `Invalid rewrite argument ... but `f ..``; `expected type `F ..` is not an inductive type`; `change`/`rfl`/`show` "not definitionally equal"; Note "definitions were not unfolded because their definition is not exposed: X ↦ n" | `import all <module declaring the definition>` (also works for core `Init.*` and for Mathlib, e.g. `import all Mathlib.Basic.Real.Basic` for casts into ℝ such as `√↑(Int.natAbs 1) = √1`) | ~40 |
| (c) private declaration referenced from an exposed body / public signature | `Unknown identifier `x`` where `x` is `private` in the same file; `failed to synthesize` where the instance is a `private instance` of the same file | drop `private` (name and statement unchanged) | 12 |
| (d) exported `rfl` theorem | `Not a definitional equality ... Note: This theorem is exported from the current module. This requires that all definitions that need to be unfolded to prove this theorem must be exposed.` (error at column 0 of the declaration) | proof `:= rfl` → `:= by rfl` (same statement; the proof is then elaborated privately, where `import all` applies). The theorem is no longer a `dsimp` rfl-lemma. | 8 |
| (e) lemma / instance / simp set / tactic extension lost | `unsolved goals` (e.g. `⊢ Nat.Prime 37` — the `norm_num` prime extension), `simp made no progress`, `failed to synthesize`, `No goals` | private `import` of the gap modules whose constants match the goal tokens; if the file fails again, the whole minimised gap (`port_closure_gap.py --apply`, 300–1000 lines) | ~20 |
| (f) exported definition body needs an unexposed imported definition | error inside a `def`/`abbrev`/`instance` in the `@[expose]` section: `Type mismatch` / `Application type mismatch` / "not unfolded because their definition is not exposed" even after `import all` (import all does not reach exported bodies) | `@[no_expose]` on that declaration (body becomes private, statement unchanged; dependents that unfold it then need `import all` of this module) — e.g. S54/Hodge27Form `eA2`, Heegner/AlgebraicEndomorphism `algEndHom`, `homMapRingEquiv`, S75/EtaleRealisation `isShortNF_curveX3SubX` | ~8 |
| (g) `private instance` of a former plain file | a downstream file fails `failed to synthesize` / `rewrite ... did not find pattern` because an instance (e.g. `Fact (Nat.Prime 5)` from S51/Rank5077 `prime_five'`) was private: in plain files private instances still leaked to importers, in modules they do not | drop `private` on every `private instance` in the closure (37 instances, 20 files, round 15) | 20 |
| (h) heartbeat timeouts after `import all` | `(deterministic) timeout at `whnf`/`isDefEq`` | `set_option maxHeartbeats 1000000 in` before the declaration | 3 |
| build cycle | `build cycle detected` | caused by a bad `import all TauTrack.X` (regex index); fixed by allowing only TauTrack modules in the file's old closure | — |

## Rounds
- Round 1: 35 failing files. Round 2: 24. Round 3: 635 listed (41 build cycles, fixed). Round 4: 22.
  Round 5: 20. Round 6: 13. Round 7: 11. Round 8: 11. Round 9: 13. Round 10: 11. Round 11: 16.
  Round 12: 16. Round 13: 10. Round 14: 13 (764 of 1857 compiled, rest blocked). Round 15: 5 (777). Round 16: 15 (828). Round 17: 10 (840). Round 18: 10 (862). Round 19: 10 (889). Round 20: 4 (909; LocalInvolution compiled after the other agent's fix). Round 21: 6 (919). Round 22: 7 (931). Round 23: 8 (946). Round 24: 7 (962; LargeImage/Minkowski needed the full closure gap: instance `Module.IsTorsionFree ℚ_[p] (AlgebraicClosure ℚ_[p])` timed out without it, and raising synthInstance heartbeats ran out of 8 GB). Round 25: 7 (984). Lesson: a `@[no_expose]` def (e.g. S56/Sha27ThreeMuEquiv `h1WeilDualAt`) needs `import all` of its module in every file that unfolds it, even through a local wrapper (Szpiro/KummerDual11). Round 26: 9 (1233). Round 27: 3 (1261). Round 28: 5 (1272; Corners/Embeddings/MatrixLift needed the full closure gap for `Matrix.adjugate` simp lemmas). Round 29: 2 (1280). Round 30: 2 (1285). Round 31: 3 (1288; Kolyvagin/FiniteSingular: a TauCeti import brought a public `isElliptic_integralModel_baseChange` that shadowed the file's private one of the same short name — dropped `private`; plus the full closure gap). Round 32: 3 (1291). Round 33: 3 (1295). Round 34: 2 (1300; Kolyvagin/Main: `private structure RingClassLocalData` unprivated; `public import TauTrack.BSDLadder.Curve19a1` for the public instance `Fact (Nat.Prime 19)` used in a theorem signature). Round 35: 7 (1310). Round 36: 5 (1324). Round 37: 7 (1377; FrobCong heartbeats; EveryD11 and GenusOneBridge `import all` incl. Fin.cons, Units.mk0, diagGL for a `congr 1` closed by defeq). Round 38: 12 (1412; FrobCongOne heartbeats (2); Package1719 `import all` BinaryQuadraticForm.Basic for `decide`; ShaThree19Kummer took KummerDual11's `import all` set). Round 39: 9 (1427). Round 40: 5 (1448). Round 41: 7 (1458; HeegnerDenom/BaseOneCoord `@[no_expose]` on `B_triv_h`, `F_triv_h` + heartbeats). Round 42: 10 (1473). Round 43: 8 (1493; the unprivate loop's pattern fixed for primed names). Round 44: 4 (1514). Round 45: 5 (1524). Round 46: 5 (1540; `attribute [local instance]` of a `private theorem` Fact instance is invisible in public statements — dropped `private` in Bezout89/113). Round 47: 2 (1545 compiled, 312 failed-or-blocked). Round 48: 4 (1550; Instance89/113 unblocked by removing round 43's `@[no_expose]` on BridgeOfAFricke `DenomBridge.ofA_of_rat_T0`). Round 49: 3 (1579; FrobFour needed `import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint` for the instance `Finite W.Point`). Round 50: 3 (1594; StrongBSD89/113 dropped `private` on the local-instance theorems `fact_prime_N_bsd`, `isElliptic_nsE{1,2}_N` used in public statements). Round 51: 1 (1606; FixedDescent fixed by port_fix.py alone). Round 52: 1 (1607; FixedSelmer: `E.pointRes_eq_zero_iff` dot notation failed silently as "Invalid rewrite argument … `?m` is a value of type `?m`" — a missing (non-re-exported) import; added `import` of GaloisCohomology.FixingSubgroup, ContCohomology.Corestriction.Basic, AbsoluteGaloisGroup.FiniteExtension). Round 53: 5 (1625; new class: `open private X from M` does not work across modules — PairInformation's `open private cyclicLift detect_digit from …KernelSplit` deleted and `private` dropped on both in KernelSplit (same namespace)). Round 54: 2 (1646; port_fix.py alone). Round 55: 1 (1650; FrobMoment `open private`). Swept all `open private` in module files of the closure (by a script, not kept): each `open private X from M` was deleted (same or parent namespace) or replaced by `open NS (X)`, and `private` dropped on X in M. Exceptions: RationalRelax `restrict_away` stays private (name clash with ExchangeObstruction's) and ProbeRestriction gets `import all TauTrack.Corners.InertTwists.RationalRelax` instead. Plain (non-module) files outside the closure that `open private`d a now-public name had that line deleted (DefiniteBoundary, NegativeDetector, NormRingAt, NormUnitFresh, OddParents, PairingCharge); ShimuraKohnen plain files untouched). Round 56: 1 (KolyvaginDeep/Main: unprivating `eq_of_ringClassRedAt_eq_ringClassFrobRedAt_deep` required its five private helpers `*_main` to be public too; the unprivate loop). Round 57: 1 (FrobMoment, LocalAnnihilator, RingAnnihilator had MULTI-LINE `open private` blocks that the sweep cut to their first line; now one `open TauTrack.KolyvaginDeep (…)` with every name, `private` dropped on `cast_reductionHom_mapAlong_fs`, `map_P0_F_eq_fs` (FiniteSingularDeep), `deepHeegnerSystem_red_partialDerivative` (Main)). Round 58: 1 (1651; LocalAnnihilator proof repair, see below). Round 59: 1 (1652; RingAnnihilator: `import all` of TauCeti ClassFieldTheory.ClassField and Affine.Point.NonsingularReduction — the "not unfolded because their definition is not exposed" note names `classField`, `Affine.nonsingularReductionHom`). Round 60: 1 (1766; RationalRelax: "a non-private declaration `restrict_away` has already been declared" — the sweep's unprivate of ExchangeObstruction `restrict_away` clashed with RationalRelax's private one. Reverted to `private` there; its users ShadowLift, ResidualChild, EarlyJump get `import all TauTrack.Corners.InertTwists.ExchangeObstruction`; plain NegativeDetector restored. Same treatment pre-emptively for OldPrimes `pairing_eq` (private one in SingletonLocal): private again; ExchangeTerm, RiseTerm, LiftSum get `import all …OldPrimes`; plain PairingCharge restored). Round 61: 1 (1793; RayValue fixed by port_fix.py alone). Round 62: 2 (1796; RayDivisor, RayLocal by port_fix.py alone). Round 63: 1 (1798; RayOrigin by port_fix.py alone). Round 64: 4 (1804; TransferPoints, TransferSquare, RayDepth, RayTransport by port_fix.py alone). Round 65: 2 (1812; TransferClass, RaySeed by port_fix.py alone). Round 66: 1 (1818; TransferPlace by port_fix.py alone). Round 67: 1 (1819; TransferLocal by port_fix.py alone). Round 68: 1 (1845; DetectorProbe by port_fix.py alone: `import all` of TauCeti DedekindDomain.PrimesAbove for `primesAbove`). Round 69: 0 — `lake build TauTrack.External.Headline`: "Build completed successfully (32840 jobs)." Round 70 (no edits): same, clean no-op success. All 1,857 closure modules compile.
- The count in brackets is the number of closure modules neither failing nor importing a failing one,
  computed from each round's list of failing modules.

## Files that needed work by hand (all resolved)
- RESOLVED (round 48), `Level89/Instance89`, `Level113/Instance113`: the `bezout89`/`bezout113` signature
  failed because `denom89.base` could not be unfolded in the public scope. All of `denom89`,
  `ofWeightFourFrickeBridge_of_h`, `ofWeightFourFrickeBridge` and `periodBridge_of_weight_eq` were exposed
  (tactic-built `def` bodies ARE exported in an `@[expose] public section`); the chain stopped at
  `HeegnerDenom/BridgeOfAFricke` `DenomBridge.ofA_of_rat_T0`, which round 43 had marked `@[no_expose]`.
  Fix (option (i)): removed that `@[no_expose]`; the exported body then needs five helpers to be public,
  so `private` was dropped on `cOfA'`, `eichler_notMem_of_d_ne_zero'`, `mdiff_ydExt'`,
  `weighted_eq_of_sq_eq_weightedR'`, `wp_sub_mul_d_sq_eq_A_of_notMem'` (the unprivate loop below).
  Visibility only; no statement, body or name changed; Instance89/113 are unchanged.
  Lesson: before adding `@[no_expose]` to a constructor whose projections are later unfolded
  (`D.base`, `D.d`, …) by downstream signatures, prefer unprivating its helpers.
- RESOLVED (round 20), `TauTrack/Kolyvagin/LocalInvolution.lean` (blocked 577 closure modules): line ~890, theorem
  `exists_mem_unramified_evalH1_eq`: `failed to synthesize ContinuousSMul (AbsoluteGaloisGroup ?F ⧸
  separableClosureInertiaSubgroup ?F) ↥(FixedPoints.addSubgroup …)` (typeclass timeout, metavariable
  `?F` not yet assigned). Tried: full closure gap, `import all` of LocalAtKolyvaginPrime and
  Unramified.Cohomology, `synthInstance.maxHeartbeats 400000` (then `whnf` timeout). Suspect an
  instance that used to be `private`/local in a former plain file or an elaboration-order change;
  needs a look by hand (a proof repair giving `F` explicitly is probably enough).
- RESOLVED (later rounds), round 17 failures: Kolyvagin/LocalTorsion, S56/Sha27ThreeTamagawa,
  ShimuraKohnen/TwistCentral, BSDLadder/{Curve17a1, Curve19a1, PrimeLevelCurve, Rank389Clause},
  HodgeRho/PsiCrossCancel (`No goals` — some tactic step now closes earlier; likely needs a
  one-line proof repair), S75/WeilPencil.

## Notes from rounds 18–20
- Instances in a public signature need a PUBLIC import: a private `import` (e.g. of
  `TauCeti.Data.Nat.Prime.Basic` for `Fact (p : ℕ).Prime` with `p : Nat.Primes`) is not seen when the
  statement is elaborated, though `example`s in the same file do see it (Kolyvagin/LocalTorsion).
- Unprivate loop: a shell loop (not kept) re-checks a file and drops `private` on every name in a
  "A private declaration `X` ... would need to be public" note until none is left.

## Proof repairs beyond imports / visibility
- Corners/InertTwists/LocalAnnihilator (round 58, line ~232): the first goal after
  `refine ⟨F, hFfin, d • Q_F, ?_, ?_⟩` is `d • Q_F ∈ ↑(reductionHom (valuation F)).ker`, whose point group uses the local
  `DecidableEq F := Classical.decEq F`, while `Q_F` carries `Subtype.instDecidableEq`; `change … = 0` no longer
  closes the gap. Now `suffices key : reductionHom (valuation F) (d • Q_F) = 0 by convert (AddMonoidHom.mem_ker …).mpr key
  using 2; first | … | (simp only [SetLike.mem_coe]; exact iff_of_eq (by congr; all_goals exact Subsingleton.elim _ _)) | …`
  (DecidableEq is a subsingleton); the rest of the bullet proves `key` unchanged. Same goal, same statement.
  Also `import all` of Mathlib Subgroup.{Ker,Map}, EllipticCurve.{Weierstrass, Affine.Basic, Affine.Point} (tried first; kept, harmless).
- Corners/InertTwists/SelmerRestriction line 109: `simp only [yQ, AddEquiv.cast_apply, Affine.Point.cast_some hWself]; rfl`
  gained `Affine.pointMap_some` in the simp set (`pointMap` body no longer unfolds by `rfl`; same goal, round 50).
- Level113/BasePoint113 (line 237): argument `j_tau113 : j tau113 = (-3375 : ℂ)` was expected at
  `j tau113 = ((-3375 : ℚ) : ℂ)` (defeq through `Rat.cast`, no longer unfolded); now
  `(by rw [j_tau113]; push_cast; rfl)` (same proposition, round 48). 89 twin unaffected (8000 > 0).
- HodgeRho/FourfoldClasses `trace_eq` proof: deleted `rw [Representation.norm, map_sum]` — with
  `import all Mathlib.RepresentationTheory.Basic` the preceding `simp [GroupAlgebra.average]` already
  unfolds and distributes the norm (statement unchanged). Same repair in HodgeRho/WedgeMonomial (line 396).
- GrossZagier/GrossProjections `newform37b`: field `isNew := f37bχ_mem_cuspFormsNew` became
  `by rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]; exact f37bχ_mem_cuspFormsNew` (the
  exported def body cannot see through `ofForallPrime`; same value). Also `import all` of
  Newforms.{Basic, Eigenform, EigenFromPrimes, OrthogonalBasis, FullEigenform}.
- LargeImage/TateTransvection `exists_root_fixed`: `by_cases hA : P` → `rcases Classical.em (P) with hA | hA`
  (the `Decidable P` search timed out even under `classical`; same statement).
- Corners/Embeddings/GrossLink `optEmbEquivTernSet` (lines 528, 539): `(by rw [x.2.1])` as the argument of
  `.trans` got stuck on a metavariable right-hand side; now `(show <lhs> = <rhs> by rw [x.2.1])` with the
  types written out (same proof).
- Corners/Embeddings/GrossProp64Trace line 835: `not_isSquare_rat_of_neg` became ambiguous once
  GrossZagier/GrossGenus's copy lost `private` (class c); qualified as `QuadFieldConj.not_isSquare_rat_of_neg`
  (the one it resolved to before).
- KolyvaginDeep/FiniteSingularDeep `heegnerSystemOfDvd`: `def` → `noncomputable def` (new error class (i):
  "Compilation failed, locally inferred compilation type differs from type that would be inferred in other
  modules … PointCoeff" — a module-system compiler limitation; `@[no_expose]` does not help). Value unchanged.
- Heegner/Level11HeegnerSystem `frob_cong_coords_eq`: `set_option maxHeartbeats 1000000 in` (class h).
- IsogenyBSD/Transfer line 328: `Hom.pointMap_surjective_of_odd_degree … hdeg` → `by convert …` (two
  `DecidableEq ℝ` instances, `Real.decidableEq` vs the local one, no longer unify by defeq).
- HeegnerDenom/{DeltaFormN, PrimeLevelBridge}: their `private abbrev Γ0N` (unprivated by the round-18 fixer)
  collided with `WeightTwelve.Γ0N` downstream ("Ambiguous term Γ0N" in Bezout89/113, CmIdealFourteen,
  WeightTwelveInstance). Now `protected abbrev Γ0N`, in-file uses written `DeltaFormN.Γ0N` /
  `PrimeLevelBridge.Γ0N` (same constant, same statements).
- `0 • x` reducing to `0` by defeq after `fin_cases` needed `import all` of the module defining the
  cohomology class's ingredients (S56/Sha27ThreeRelaxedReal: ContCohomology.ShortExact).
- `:= rfl` → `:= by rfl` (class d), 24 proofs, e.g. Braiding/LatticeTheta, BSDLadder/{Newform11,
  Newform37, Newform389, NewformHalfDiff, PrimeLevelNewform, Rank37Derivative, Rank389Mellin,
  Curve17a1, Curve19a1}, FontaineLaffaille/{WildGalois, SupersingularFormal, OrdinaryFormal},
  BSDBridge/InvariantsBridge, Kolyvagin/DescentConj, S75/TateHom, TwistFamily/DerivSeries
  (search the port's diff for `by rfl`).
- `set_option maxHeartbeats 1000000 in` (class h): Heegner/MainTheoremCM, Heegner/Level11Kronecker,
  HeegnerDenom/PhiTwo (2).
- `@[no_expose]` (class f) and dropped `private` (classes c, g) are visibility-only.
