# S78: four threads in parallel, with NS (8 Dec 2026)

The owner, 8 Dec 2026, after the workshop went public and his Zulip introduction was posted: continue the work. From
the live threads of `docs/REVIEW-2026-12-07.md` he chose four (Fontaine–Laffaille rank two; Jacobi forms and the plus
space; the Hodge `ρ`-twin with the `L′` rung of BSD) and added Navier–Stokes, which was not blocked. Four lanes ran as
subagents, each in its own folder; the main session reviewed, rebuilt, checked axioms and committed each one. NS went
to the S73 session with the owner's words.

| Lane | Folder | Result | Commit | STRUCTURES |
|---|---|---|---|---|
| A, Fontaine–Laffaille rank two | `FontaineLaffaille/{PeriodCris, PeriodRankOne, RankTwo, RankTwoGalois}`, then `{RankTwoNonsplit…, RankTwoInertia, PeriodFrob, RankTwoBridge}`, then `{…, FlagDevissage, TateComparison}`, then `{OmegaTwo, TateModel, FlagExtension, SerreTateSheet}`, `{SupersingularFormal, SupersingularCurve, OrdinaryFormal}`, `{HasseBridge, OrdinaryReduction, SupersingularFrob}`; S79: `LargeImage/{Minkowski, LineChar, TateTwist, AtP, Semistable}`, then `{Transvection, TateTransvection, GaloisImage, Curves}`, `{TorsionCoeffBridge, QuadraticImage}`, `{SahRestriction, ComplexConj}`, `Index11/{Twist, Rank, Saturation, MorePrimes}` | the truncated crystalline period `O/p`, `ϖ = p^{1/p}`; `#Hom(M, A) = p²` for the rank-two extensions (wild period: `p`); `T*` exact; FLSplit's splitting made Galois-equivariant; Serre's `ω₂`; `E_q[p] ≅ T*(M)` over `ℚ̄_p` | `dd04cdc`, `4f894ee`, `8fd7380`, `1d57cf9`, `b1a72ac`, `9085c0c`, `7608eea`, below | 1.148, 1.150, 1.155, 1.158, 1.174, 1.179, 1.185, 1.191, 1.200, 1.203, 1.206, 1.207, 1.217 |
| B, Jacobi ↔ plus space | `ShimuraKohnen/{HeckePlus, ShimuraPlus, CohenEisenstein}`, then `{…, LiftUnfold, LiftDominate, HalfBessel}`, then `{VIntegral, LiftFourier, LiftCusp, LiftWitness, LiftHecke, LiftHeckeN, LiftWitnessTwelve, TwistCentral, PeterssonNorms}`, then `{CentralNonvanishing, LiftAdjoint}`, then `{AdjointFourier, AdjointUnfold, AdjointRay, AdjointValue, PoincareFour}`, then `{PoincareJacobi, PoincareExpansion, PoincareUnfold}`, `{PoincareTheta, PoincarePairing, AdjointDecay, PoincareAdjoint}`, `{PoincareSeed, PoincareSeedN, PoincarePairingN}`, `{TwistGeneral, TwistMinusThree}`, `{TwistMinusFour, TwistKernelD, KDatumMinusThree, LiftIntegralD}`, `{LiftUnfoldD, LiftZeroM3}`, `{LiftFourierM3, LiftCuspM3}`, `{AdjointD, AdjointM3, KohnenZagierM3}`, `{GaussSign, TwistLocal, TwistAllD}` | Kohnen's `T(p²)` = Jacobi `T(p)`, the plus space Hecke-stable; the Shimura lift on coefficients, `c(tn²) = c(t)λ(n)` with `λ` a Hecke eigensystem of weight `2k − 2`; Cohen's numbers lift to `σ_{2k−3}`; the `D = −4` and `D = −3` theta lifts are cusp forms of weight `2λ` with Kohnen's coefficients; `φ₁₀,₁ ↦ −4096·ΔE₆` (`D = −4`), `1024√3·ΔE₆` (`D = −3`); unconditional Kohnen–Zagier for `ΔE₆` at `D = −4` and `D = −3` with `L(ΔE₆ ⊗ χ_D, 9) > 0`; uniform Weil intertwining and `kdD : KDatum` (lift, adjoint, `PlusPair`) for EVERY fundamental `D < 0` | `eb534a8`, `6a8e7fb`, `7e82e1b`, `486a38a`, `ae7310e`, `1c0d33b`, `9744ad5`, `0223497`, `2c2c06b`, below | 1.147, 1.151, 1.160, 1.162, 1.164, 1.168, 1.172, 1.176, 1.178, 1.183, 1.187, 1.195, 1.202, 1.208, 1.214, 1.220, 1.222, 1.229, 1.230, 1.231, 1.233 |
| C, Hodge `ρ`-twin | `HodgeRho/{EisensteinCM, EtaleRho, TateRho, FrobeniusRho, EisensteinHom}`, then `{MixedRho, CrossTerm, CrossEdge, GaussEnd, PsiCross, PsiCrossLocal, PsiCrossHecke, …}`, `{PairWeight, AlphaBeta, FourfoldEdge, FourfoldTate}`, `{AlphaBetaLocal, FourfoldEuler, FourfoldClasses}`, `{WedgeMonomial, CMEigenbasis, FourfoldGalois, GraphDivisors, InertiaInvariants}`, then `{IsotypicFrobenius, LocalFrobenius, LocalInertia, FrobeniusSplit, WeilGraph}`, `{FourCurves, EulerTwoThree, InertiaTwistTwo, InertiaTwistThree}`, `{EulerActual, RankinPsiSq}`, `Grossen/{IdealData, OfIdealData, LocalGlobal, OfIntegral, GaussianPsi, GaussianPsiSq}`, `HodgeRho/{PsiSqIdelic, PsiSqConductor, RankinPsiSqFE, PsiSqResidue, PsiSqGaussSum, RankinPsiSqSign}` | Hodge = Tate for `E_ρ × E_ρ` with the genuine Galois action (rank 3 over `ℚ`, 4 over `ℚ(√−3)`); the double pole of `L(H²(E_i × E_ρ))` unconditional; Tate in `L`-function form for `H⁴(E_i² × E_ρ²)` (orders 11 and 18), which is `Λ⁴H¹` as an Euler product, with Artin formalism and a Galois model whose ranks equal the pole orders; `L(f₁₆ ⊗ f₂₇, s) = L_K(Ψ², s)` entire with exact root number `W = +1` and symmetric FE `Λ(5 − s) = Λ(s)` | `1f19e7c`, `eb534a8`, `bf07659`, `e15bc00`, `0cef01e`, `4621e3d`, `8c6da7b`, `db27c35`, below | 1.145, 1.152, 1.157, 1.163, 1.166, 1.169, 1.175, 1.182, 1.188, 1.194, 1.201, 1.204, 1.213, 1.223, 1.232 |
| D, BSD rank one | `BSDLadder/{Newform37Shells, Newform37, Rank37Integrals, Rank37Derivative, Rank37Clause}`, then `Newform389…`, `Rank389…`, then `{FormalEichlerShimura, EichlerShimura37, X0ThirtySevenCurve, X0ThirtySevenShells}`, then `{HondaParametrization, EichlerShimura11Honda, BSD37LeadingCoeff, Traces389Feasibility, X0ThreeEightyNineShells, X0ThreeEightyNineCurve, Traces389Honda}`; S79: `GrossZagier/{Embeddings, Brandt37, Orders37, GrossPoints37, GramPrime, Brandt11, Orders11, GrossPoints11, Sheet}`, `Heegner/{Level37Tables, Level37Forms, Level37Identities, Level37}`, `Heegner/{BirchManin, ManinPaths, TableChar, Level37Twist}`, `GrossZagier/{Gross37Twists, EichlerCount37}` | `newform37 : Newform 37 2` from theta series; `L′(f, 1) ≠ 0` by an exact series bound; analytic rank 1; `newform389` with analytic rank 2; `Traces37` proved, so BSD's rank clause for 37a1 holds unconditionally | `4255971`, `4fdbc10`, `e217e2d`, below | 1.149, 1.154, 1.161, 1.184, 1.190, 1.198, 1.211, 1.224 |
| E, Szpiro (modelling) | `Szpiro/{Ratios, ModularDegree11, FaltingsHeight}`, then `{Montgomery, MontgomeryLattice, MontgomeryBoxes}`, then `{ArchimedeanTerm, MontgomeryDeligne, X0ElevenCurve, CurveLift, X0ElevenParametrization}`, then `{RealPeriodLattice, ManinLattice11, HasseInvariant, CartierHasse, EichlerShimura11, RealPeriodPositive, ShaFive11, AtkinSwinnertonDyer}`, then `{AtkinSwinnertonDyer11, KernelPoint11, KummerDual11, Places11, Differential11, Tamagawa11, LocalCondition11, Reduction11, SelmerDual11, RelaxedDual11, StrictSelmer11, SelmerBound11}`, then `{FaltingsIsogeny11, ShaThree11}`; S79: `Kolyvagin/{LocalTorsion, LocalTorsion11}`, `Heegner/{CMPoints, Level11Identities, Level11}`, `Kolyvagin/{KolyvaginArgument, LagrangianEigen, LocalAtKolyvaginPrime, ConjugationAction, Conjugation, LocalInvolution, LocalGlobal, Reciprocity, RhoBar, Surjective}`, `{UnramifiedEvaluation, LocalFrobenius, GlobalFrobenius, JointImage, KolyvaginPrime, FrobeniusValue, ChebotarevField, ChebotarevStep, KolyvaginSystem, SelmerSystem, DerivativeInvariance, DescentClass, HeegnerSystem, DescentConj, HeegnerSigns, HeegnerLocal, FiniteSingular, HeegnerSingular, RingClassTower}` | Szpiro ratios of the ladder curves (`σ(11a1) = 5`, others 1); Silverman's formula for the Faltings height; Frey's height conjecture ⇒ Szpiro; Zagier's degree formula at 11 and Deligne's minimum at `j = 0`, under two named inputs, both since proved (1.167, 1.173); Eichler–Shimura for 11a1 by the Cartier operator, hence modularity, the rank clause, and BSD for 11a1 given `#Ш = 1` (1.177); the 5-descent, `Ш(11a1)[5] = 0`, and BSD for 11a1 from `Ш[3]` and `Ш[p ≥ 7]` alone (1.186) | `3c1ccbe`, `e734e5a`, `97411ce`, `83a1d74`, `5f5d0df`, `f13b98a`, `db26a03`, below | 1.156, 1.159, 1.165, 1.167, 1.173, 1.177, 1.180, 1.181, 1.186, 1.189, 1.196, 1.205, 1.218, 1.221, 1.225, 1.226, 1.227, 1.228 |
| NS (S73 session) | `S73/{DyadicViscousExistence, GalerkinFlow}`, then `{GalerkinLiouville, LerayHopfBounds, LerayHopf}` | the viscous dyadic model by Duhamel, blow-up for `α < 1/4`; the Galerkin flow as a Mathlib `Flow`; then Liouville for the inviscid Galerkin flow (Lee 1952) with Kraichnan's equilibria invariant, and Leray–Hopf weak solutions on `T³` in Fourier variables as limits of Galerkin approximants | `1802dea`, `0501481`, `ccf706e`, `a1378e1`; `f5a7327`, `ea1dcb7`, `214d0f0`, `2efde39`, `b6225be`; `2b73ee0`, `5621151`, `2a119eb`, `c177757`, `d52576d`, `7d8f39c`, `7c75a1f`, `349f707`, `b4905a7`, `91e7f70`, `044d53e`, `150f172`, `a5a52a7`, `75f41cb` | 1.146, 1.153, 1.192, 1.193, 1.197, 1.199, 1.209, 1.210, 1.212 |
| S80, RH/GRH equivalences | `S75/{WeilConverse, WeilEquivalence}`, `S75/{LiCriterion, LiDerivative, LiEquivalence}` | Stages W & L complete (10 Dec 2026): unconditional `Weil positivity ↔ RH/ERH/GRH` (including real-space Barner–Weil, 57/57 public decls) and unconditional `Li's criterion ↔ RH/ERH/GRH` (Stage L1 zero unboundedness, multiplicity-weighted & distinct-zero Li criteria, Xian-Jin Li's 1997 complex & pure real-variable derivative formulas, 87/87 public decls) across `ζ`, `ζ_K`, Dirichlet `L(s, χ)` + global `TauCeti.GRH`, ideal & ramified ray class `L(s, ψ)`, and `IsCuspCompletion` cusp forms (standard axioms, `module` system) | `6d86500` (PR #3), `b71fde9` (PR #5) | 1.234, 1.235 |
| S81, Odlyzko–Poitou & corollaries | `S75/{BarnerRealSpace, SechPositivity, OdlyzkoPoitou, AnalyticCorollaries}` | Complete (10 Dec 2026, 155/155 theorems on standard axioms): pure real-space Barner–Weil explicit formulas & positivity for `ζ_K` and Dirichlet `L(s, χ)`; sharp unconditional Odlyzko–Poitou (`4π e^{1+γ} ≈ 60.84`, `4π e^γ ≈ 22.38`) and ERH Odlyzko–Serre (`8π e^{γ+π/2} ≈ 215.33`, `8π e^γ ≈ 44.76`) discriminant bounds + finiteness of Hilbert class field towers; Ihara's `γ_K` lower bound + Chowla–Selberg class-mean bound `< 1 + γ`; Lagarias (1999) strong positivity; Yun–Zhang (2017) derivative positivity; unconditional `Ω_±(x^{1/2−ε})` Chebyshev oscillations | `0564453` (PR #6) | 1.236 |
| S82, Uniform KZ (`S₁₈, S₂₂, S₂₆`), `Index11` 2-descent, & Kolyvagin K1 | `ShimuraKohnen/{GaussAllD, LiftZeroAllD, LiftFourierAllD, LiftCuspAllD, AdjointAllD, KohnenZagierAllD, PoincareWeightK, KohnenZagierWeightK}`, `Index11/Descent/{Model, Obstruction, Count, Rank}`, `Kolyvagin/{RingClassDihedral, Main}` | Complete (11 Dec 2026, 14 files, 14,397 lines, 0 warnings, standard axioms): unconditional Kohnen–Zagier across ALL fundamental `D < 0` for all three 1D odd-`λ` level-one spaces (`ΔE₆`, `ΔE₄E₆`, `ΔE₄²E₆`) + Waldspurger non-negativity & ratios; complete 2-descent on `E^{(−7)}/ℚ` (`#Sel₂ = 2`, `Ш[2] = 0`, `11a1(ℚ(√−7)) ≅ ℤ ⊕ ℤ/5`); generalized dihedrality of `ringClassFieldOf K f`, compatible tower generators/transversals, full Kolyvagin K1 over `K` & descent to `ℚ` (`ε = ±1`), and concrete `11a1`/`37a1` instantiations discharging `(h1), (h2), (h3), (h5)` | `0e0c885` (PR #7) | 1.237–1.239 |
| S83, Unconditional H2 Heegner system & `Ш(11a1/ℚ)[p] = 0` (`p = 3, 7, 13, 17, 19`) | `Heegner/{AlgebraicEndomorphism, ModularPolynomialKronecker, MainTheoremCM, Level11JMap, Level11Neg8, Level11Kronecker, Level11HeegnerSystem}` | Complete (11 Dec 2026, 7 files, 17,309 lines, 0 warnings, standard axioms): `End_alg(E_L) ≃+* L.lattice.leftOrder` & `H_D ∈ ℤ[X]`; `Φ_p ∈ ℤ[X, Y]` + Kronecker mod `p`; Level-1 Main Theorem of CM (`K(j(O_f)) = K[f]` + global-sign Artin reciprocity); exact integer `J₁/J₂` map on `11a1`, degree-12 fibers, universal integrality, `w₁₁`, Hecke Eichler identity; `D = −8` base point; smooth-coordinate Level-11 Kronecker congruences `Ψ_ℓ, Ψ_ℓ^Y`; full `RingClassHeegnerPoints` over `ℚ(√−7)` and `ℚ(√−2)` yielding completely unconditional `Ш(11a1/ℚ)[p] = 0` for `p = 3, 7, 13, 17, 19` | `84325a0` (PR #8) | 1.240 |
| S84, Positive-`D` KZ (`Δ, ΔE₄, ΔE₄²` + `L(Δ, 2, 4, 6) > 0`) & Uniform Analytic Gross–Rankin–Selberg | `ShimuraKohnen/{PosPlusSpace, TwistPosAllD, AdjointPosAllD, PoincarePos, LiftDefsPosAllD, HMuPosAllD, LiftCRPosAllD, LiftUnfoldPosAllD, LiftZeroPosAllD, LiftFourierPosAllD, LiftPosAllD, KohnenZagierPosAllD}`, `GrossZagier/{TunnellQuaternions, RankinSelbergOne}` | Complete (11 Dec 2026, 14 files, 19,204 lines, 0 warnings, 42/42 headline theorems on standard axioms): unconditional Kohnen–Zagier across ALL fundamental `D > 0` (incl. `D = 1`) for `Δ`, `ΔE₄`, `ΔE₄²` (completing all six 1D level-one cusp spaces), exact integer-square ratios, and unconditional `L(Δ, 2), L(Δ, 4), L(Δ, 6) > 0`; level-32 Pizer order `R₁ = ℤ⟨1, ω⟩ + 4𝒪_H` + exact `ℤ³` bijection `coeff n (tunnellSeries 1) = e₁(n) − e₂(n)` (`n ≡ 3 mod 8`); uniform analytic Gross–Rankin–Selberg theorem `⟪f, tr(Θ_K · E₁^{(N,D)})⟫ = (N/(8π²))√|D| L(f, 1) L(f ⊗ χ_D, 1)` for all `N`, `D < 0`, weight-2 eigenforms `f` | `s84/central-value-bridge` (PR #9) | 1.241–1.242 |
| S85, Gross Prop. 8.3 & Prop. 6.4 → Unconditional Tunnell–Waldspurger (`n ≡ 3 mod 8`) & Gross Definite Formulas (`11a1`, `37b1`) | `GrossZagier/{GrossGenus, GrossTraceLocal, GrossTraceAllD, GrossProjections, GrossHeightTunnell, GrossHeightPrime, GrossHeight37, TunnellWaldspurger, GrossDefiniteFormula}` | Complete (12 Dec 2026, 9 files, 54,105 lines, 0 warnings, 22/22 headline theorems on standard axioms): Gross Prop. 8.3 global trace `[q^m] tr_{N\|D\|→N}(Θ_K · V_N Θ_K) = grossTraceRHS N hD_fund m` for all `N`, `D < 0` (`χ_D(N) = -1`), `E_{1,N,D}` trace decompositions, Eisenstein & `M₂(Γ₀(16))` orthogonality; Hasse–Minkowski embeddings, Minkowski class completeness `h(B₁₁) = 2` & `h(B₃₇) = 3`, free transitive `Cl(K)`-actions, local odd/even prime gluing, and Gross Prop. 6.4 at levels `32, 11, 37`; unconditional Tunnell–Waldspurger (`π²/2`, all squarefree `n ≡ 3 mod 8`, `L(f₃₂, 1) ≠ 0`, `L(f₃₂ ⊗ χ_{-n}, 1) = 0 ↔ c_n = 0`, `E32Q.LFunction` match) and Gross definite formulas for `11a1` (`2π²/5`, `L(f₁₁, 1) ≠ 0`) and `37b1` (`4π²/3`, `L(f₃₇b, 1) ≠ 0`) | `14bf308` (PR #10) | 1.243–1.244 |
| S86, Cauchy–Dirichlet × Metaplectic–Howe Framework Unification (`S57(g)` + all-`\|D\| m²` KZ + odd-rank `Mp₂ → Γ₀(4)`) | `GrossZagier/{QuaternionBrandtSystem, FrameworkUnification}`, `ShimuraKohnen/SquareClassAllD`, `Braiding/MetaplecticHoweBridge` | Complete (12 Dec 2026, 4 files, 6,853 lines, 0 warnings, 62/62 headline theorems on standard axioms): genuine quaternion-order/bimodule `BrandtSystem` instances `brandtTheta{11,32,37}` for all `m : ℕ` + `OperatorBell` recursion + `j₃₇`-conjugate ternary theta equality `θ_{R₂⁰} = θ_{R₃⁰}` (closing both `Brandt.lean` caveats and explaining `37a1`'s genus-1 vanishing); Witt Rankin–Selberg unification + `S57(g)` Dirichlet square-class ray module `kzRayFactor`/`kzRayWittVec` + Kohnen–Zagier Corollary 1 for ALL non-fundamental discriminants `\|D\| m²` (`m ≥ 1`) across all six 1D level-one cusp spaces (`S₁₂, S₁₆, S₁₈, S₂₀, S₂₂, S₂₆`); canonical `Mp₂(ℤ) → Γ₀(4)` Shimura factorization `thetaVec_smul_gamma0` for every even lattice of any rank (odd or even), `(O(V), Mp₂(ℤ))` Howe dual-pair intertwining, and central-charge-`3` (`s⁴ ↦ -1`) metaplectic Euclidean lattice formulas for Tunnell–Waldspurger and Gross (`11a1`, `37b1`) | `5737cc9` (PR #11) | 1.245–1.246 |
| S87, All-Genera Vector-Valued Metaplectic Siegel `Φ`-Tower & Genus-2 Yoshida–Böcherer Bridge (`11, 32, 37b1, 37a1`) | `Braiding/SiegelMetaplecticTower`, `GrossZagier/{YoshidaGenusTwo, BochererBridge, AllGeneraUnification}` | Complete (12 Dec 2026, 4 files, 5,660 lines, 0 warnings, 62/62 headline theorems on standard axioms): all-rank `covolume(Lⁿ) = covolume(L)ⁿ` (closing `ThetaInversionLattice.lean`'s caveat); vector-valued `siegelThetaVec` on `ℂ[(L^∨ / L)^n]` for every even lattice of any rank (odd or even) & discriminant, `Φ`-lowering with automatic vanishing on non-zero boundary cosets `b ≠ 0`, Cauchy direct-sum orthogonality, symplectic `gT`/`gU`/`gJ` Poisson inversion, and all-genera `(O(V), Sp(2n, ℤ))` Howe intertwining; Euclidean rank-4 realizations of all 10 quaternary lattices (`11, 32, 37`), Saito–Kurokawa–Yoshida lifts `yoshidaCusp{11,32,37b}` with **exact genus of birth = 2** in `ker Φ`, all-genera trace-zero ternary vanishing of `37a1` vs non-zero `yoshidaDiag37a`; unit-embedding bijection `r_O^{(2)}(T_red(D)) = \|Oˣ\| · #Emb(O_D, O)` (`r_I = 0`), unconditional Böcherer central `L`-value formulas at `11, 32, 37b1`, and non-zero genus (`D = -15`) & cubic (`D = -23`) class-character Böcherer sums for `37a1` | `64b3ace` (PR #12) | 1.247–1.248 |
| S88, All-Genera Symplectic Noether Moment Map, Siegel–Kähler Geodesics (`Z̈ = −i Ż Y⁻¹ Ż`), & Humbert Orbifold Walls | `SiegelNoether/{NoetherAllGenera, NoetherSiegelCalculus, NoetherBlockSplitting, NoetherUnification}` (promoted from `S73/` in S90) | Complete (12 Dec 2026, 4 files, 3,444 lines, 0 warnings, 43/43 headline theorems on standard axioms): universal odd-Casimir vanishing `tr(μ^{2k+1}) = 0`, `Sp(2n, ℝ)` geodesic equivariance & orbifold Casimirs, cone-point angular momentum `tr(J_{Z₀} μ)` (`J_i`, `(2/√3) J_ρ`), modular inversion time-reversal `act J (Z t) = Z (-t)` through `i · 1_n`, and Cartan flat Casimirs `2 ∑_i a_i^{2k}` with `charpoly(μ²) = (∏_i (X − a_i²))²`; closes line 41 of `NoetherGenusTwo.lean` (`IsCSGeodesic ↔ IsSiegelGeodesic`, `Z̈ = −i Ż Y⁻¹ Ż`), matrix Gauss quadratic locus `X N_μ X + Y N_μ Y − A_μ X − X A_μᵀ + X_μ = 0`, Kähler–Casimir energy `tr(μ²) = 2 · metricForm Y Ż Ż`, and cusp-height bound `2 tr((N₀ Y(t))²) ≤ tr(μ₀²)`; universal symplectic involution orbifold walls, Pythagorean Casimir splitting, reducible (`ℍ_a × ℍ_b`) and swap (`H₄`) Humbert walls with coupled escape witnesses, all-time `siegelThetaVec` factorization across odd/even rank lattices, and `yoshidaCusp{11,32,37b}` / `yoshidaDiag37a` factorization along decoupled Humbert trajectories | `9b627e4` (PR #13) | 1.249 |
| S89, Native Siegel–Metaplectic BSD Packages, All-`D` Orbital Böcherer Dichotomy (`37a1`), Tunnell Congruent-Number Equivalence (`n ≡ 3 mod 8`) + `E32Q` BSD Rank Clause, 9-Prime `11a1` BSD Consolidation, & Formal Siegel–Metaplectic ↔ Tate BSD Equivalence Conjecture | `GrossZagier/{OrbitalBocherer37, TunnellCongruentNumber, SiegelMetaplecticBSD}`, `BSDLadder/Level11BSDConsolidation` | Complete (12 Dec 2026, 4 files, 4,310 lines, 0 warnings, standard axioms): Klein signed-permutation `Λ²` isometry `kleinIso37` (`R₂ ↔ I₂₃`) + Gauss reduction + `SL(4, ℤ)` skew normal form ⇒ universal all-`D < 0` untwisted orbital Böcherer vanishing on `37a1`, `embC D = 0` on all 9 Heegner discriminants, and unconditional `L(cusp37b ⊗ χ_D, 1) ≠ 0` on all 4 inert Heegner discriminants (`D = -8, -19, -43, -163`); `IsCongruentNumber` (`formal-conjectures` #316) + pure-`ℤ` Nagell–Lutz `E_n(ℚ)_tors = E_n[2]` + Fermat descent `¬ IsCongruentNumber 1` & unconditional `E32Q` BSD rank clause + all-`m` twist modularity & Tunnell's (1983) full equivalence (`n ≡ 3 mod 8`) + `n = 219` rank-2 congruent witness (`L(E_{219}, 1) = 0`); `11a1` official TauCeti consolidation (`BirchSwinnertonDyer ↔ (Finite Ш → #Ш = 1)`) + new `p = 23, 37` Kolyvagin certificates (`Ш(11a1/ℚ)[p] = 0` across `{2, 3, 5, 7, 13, 17, 19, 23, 37}`); native `siegelMetaplecticBSD_{11a1, 32a2, 37b1, 37a1}`, formal `SiegelMetaplecticTateEquivalenceConjecture`, general bridge `d.MatchesTateBSD ↔ (E.BirchSwinnertonDyer ∧ Finite E.sha)`, and proved channel bridges | PR #14 | 1.250–1.251 |
| S90, Deep Lean Consolidation (`Siegel/`, `SiegelNoether/`, `GrossZagier/` 4-way splits, `datum32a2`, `¬ IsCongruentNumber 3` / `288a1`) | `Siegel/{LatticeCholesky, EvenQuatGram, SiegelPhiBridge, KleinQuadric}`, `S52/KleinBridge`, `S73/ThreeSquaresMod8`, `SiegelNoether/*`, `GrossZagier/{KleinOrbitalBocherer, HasseMinkowskiQuat, QuadFieldConj, GrossGenusTheory, GrossHeight{Tunnell,11,37}*, SiegelMetaplecticBSD}` | Complete (13 Dec 2026, 0 errors, 0 warnings, standard axioms): shared Cholesky & `EvenQuatGram N` engine, `SiegelPhiBridge`, pure-Mathlib `KleinQuadric` + `S52/KleinBridge` + general `orbitalRepSum_eq_of_kleinIso`, `SiegelNoether/` promotion + `yoshidaCusp37b_along_humbertGeodesic`, elementary `ThreeSquaresMod8`, 4-way splits of `GrossHeight{Tunnell,11,37}` with `eichler_count_{11,37}_allD`, unconditional `datum32a2`, unconditional `¬ IsCongruentNumber 3` & `congruentCurve 3` (`288a1`) BSD rank clause via `Zeta12/Rank288`, and removal of superseded `GrossZagier/Sheet.lean` | `consolidate/s90-lean-cleanup` | 1.252 |
| S91, deep run of 14 Dec 2026: 389a1 without inputs, 11a1 at all inert primes, level 32 central value, prime-level duality, 43a1, 37b1 | `BSDLadder/{KroneckerCert, Coeffs389/, Newform43, Traces43Honda, EichlerShimura37b, Rank37bValue}`, `Index11/{HeightBound, IntegralPoints, AllPrimes, ShaInert}`, `CentralValue32/`, `GrossZagier/{PrimeLevelDuality/, OrbitalBocherer43, SiegelMetaplecticBSD37b}` | Complete for the items listed (14 Dec 2026, standard axioms; STRUCTURES 1.253–1.258; `docs/DEEP-RUN-2026-12-14.md`). Supersedes the `p = 3, 7, 13, 17, 19` and nine-prime statements of S83 and S89 and the inputs `Coeffs389`, `Traces389`, `Modularity389`. |

All new files: standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), checked by the main session with
`#print axioms`; no `sorry`, no `native_decide`; lines at most 100 characters.

## Named inputs

- Lane E (1.156): `ModularParametrization11` (the Néron lattice of 11a1 is `2πi` times the period lattice of `f₁₁`)
  and `EpsteinMinimalAtRho` (Rankin–Cassels–Ennola–Diananda), each with a numerical witness script; the latter
  reduced to `ThetaReToHalf` and `ThetaHalfLineMinimal` (Montgomery 1988, compact piece; 1.159), then to the single
  elementary inequality `SixTermFar` (`ThetaHalfLineMinimal` proved; 1.165), then proved by 85 exact boxes (1.167):
  `EpsteinMinimalAtRho` is a theorem. `ModularParametrization11` is a theorem too (1.173): Fricke's functions, the
  elliptic logarithm and a modular function of weight 0; lane E has no named input left.

- Lane D (1.154): `Modularity389` reduced to `a_m(f) = a_m(E)`, and `Traces389 f`; witnessed for `newform389` at
  `p ≤ 61` and `p = 389` (1.161).
- Lane D: `Traces37` (`a_p(E) = a_p(f)` for `p ≠ 37`, Eichler–Shimura), checked at the good primes below 41. It
  replaces the `coeff` field of S51's `Modularity37`; S51's other input `LFunction37_apply_37` is now a theorem.
- Lane A (1.150): the comparison `Φ : k² ≃ T*(E)` along `κ`, the reduction of the crystalline lattice on this
  period (Fontaine–Laffaille 1982), which does not contain the conclusion.
- Lane C (1.152, shrunk in 1.157 and 1.163): `CrossHeckeInput`, reduced to `CrossDictionary` for `Ψ₀`, `Ψ₀²` (Hecke's
  construction); discharged in 1.166, so `hasPoleOfOrder_LH2Mixed_unconditional` has no named input.
- Lanes A (1.148), B, C (1.145): none. Lane A's period is identified with `A_cris/(p, Fil^p)` in its docstring only (classical, not
  formalised), and the comparison "crystalline lattice → FL module through this period" stays cited in S74.

## Open, by lane

- E (Szpiro, owner 8 Dec: "see how far we'd get using the corpus"; modelling only): `EpsteinMinimalAtRho` reduced to
  Montgomery's two lemmas on `√3/2 ≤ Im τ < 3/2`, the cusp proved (1.159); then Montgomery's second step proved, the
  lattice inequality at `ρ`, the cusp from `Im τ ≥ 1.31`, near `ρ + 1` by Conway's topograph relation (1.165); then
  `SixTermFar` by an exact cover with 85 boxes, so Montgomery's theorem, the Epstein minimum at `ρ`, the maximum of
  `y⁶|Δ|` and Deligne's minimum `h_st(27a3) ≤ h_st(E)` hold with no input (1.167). Then (1.173) `ModularParametrization11`: the period lattice of 11a1 is `2πi·Λ_f`
  (Manin constant 1), so Zagier's formula and `h(11a1) = −(1/2) log(4π²⟨f, f⟩)` hold with no input; the cusp `0`
  maps to a point of order 5 with `x = 16`. Then (1.177): the real period of a curve with `Δ < 0` is the least real
  lattice point, discharging S52's `maninLattice`; Hasse's invariant and the Cartier operator at `q⁰`; Eichler–Shimura
  for 11a1 (`a_p(E) = a(p)`, `p ≠ 11`) by 1.170's congruence route, with Hecke's `O(n)` in place of a certified sup;
  so modularity of 11a1, the rank clause, and BSD for 11a1 given `#Ш = 1`. Then (1.180): the real period for
  `Δ > 0` (`Ω = 2ω`; 37a1 globally minimal), and `Ш(11a1)[5] = 0` reduced to `#Sel_φ̂(11a1)·#Sel_φ(11a3) ≤ 5`. Open:
  that Selmer bound; `Ш[3]`, `Ш[p]` for `p ≥ 7`; the same route at 37 (lane D). Then (1.181): the
  Atkin–Swinnerton-Dyer congruences from a formal point (`C(ω) = Hω`). Then (1.186): the 5-isogeny descent on
  `X₀(11)`: `Sel_φ̂(11a1) = 0`, `#Sel_φ(11a3) = 5`, `Ш(11a1)[5] = 0`, and BSD for 11a1 from `Ш[3] = 0` and
  `Ш[p] = 0` (`p ≥ 7`) alone. Open: those two (Kolyvagin, or 3-descent at 3); congruences at `p = 2, 3, 5`.
  Then (1.189): Faltings heights across 11a3 → 11a1 → 11a2 in steps of `½ log 5` (Vélu over `ℂ`); the congruences
  at every prime; `ρ̄₃` irreducible; `docs/CS-SHA3-11.md`. Next: S79 (Kolyvagin, H1 at 11).
  Then S79 (1.196): `E(ℚ₃)[3] = E(ℚ₁₁)[3] = 0`; H1 at 11 — the Heegner point of `[11, 9, 2]` is S48's `P_{−7}`, by
  the `η²` and `E₄` automorphy factors at the CM point and three Sturm identities, exactly; generic Heegner forms
  in `Heegner/CMPoints`. Next: the K1 sheet, then K1, then K3. Then the K1 sheet (`docs/CS-KOLYVAGIN-K1.md`) and
  K1 Layer A without step C (1.205): the abstract bound `Sel = k·κ₁`, the Lagrangian involution at a Kolyvagin
  prime, reciprocity on `S`, Sah/Schur/joint image from a surjective `ρ̄_p`. Next: step C (C1–C6) and assembly.
  Then (1.218): step C and the assembly, so Layer A is complete: Theorem A
  (`kolyvaginArgument_of_isKolyvaginSystem`), `Sel = 𝔽_p·κ₁` from a Kolyvagin system away from a finite `B₀`;
  Chebotarev for Kolyvagin places, the Lagrangian involution at each. Then (1.221): reciprocity from the sum
  formula and the local conditions for TauCeti's true Selmer group, so Theorem B: a Kolyvagin family (the classes'
  own properties) gives `Sel_p(E/K) = 𝔽_p·κ₁`. Then (1.225): Layer B's abstract Heegner system, derivative points
  invariant mod `p`, descent classes by an explicit cocycle, `κ_∅ ≠ 0 ⟺ y_K ∉ pE(K)`. Then (1.226): B5 signs,
  `τκ_s = ε(−1)^{|s|}κ_s`, via linearity & conjugation of descent classes and derivative inversion. Then (1.227):
  B6 local Selmer conditions (`HeegnerLocal`), B7 finite–singular relation (`FiniteSingular`, `HeegnerSingular`),
  and full Layer A + Layer B assembly (`HeegnerSystem.isKolyvaginFamily`, `HeegnerSystem.selmerSpace_eq_span`:
  `Sel_p(E/K) = 𝔽_p · κ_∅`). Then (1.228): B1 + B3 (`RingClassTower.lean`): `abelianGaloisLevel`, `E(L)[p] = 0` for
  every finite abelian `L/K` (uniformly for all odd `p`, including `p = 3`), and the full ring class tower `K[f]`
  (monotonicity, unramifiedness outside `f`, complete splitting of inert `ℓ ∤ f`, step degree `ℓ + 1`, total
  ramification `I_w = Gal(K[fℓ]/K[f])`, local inertia surjection onto `Gal(K[fℓ]/K[f])`, and cyclicity via tame
  ramification). Then (1.239): `RingClassDihedral.lean` + `Main.lean` complete K1 (generalized dihedrality of
  `ringClassFieldOf K f`, compatible tower generators & arbitrary-class-number transversals, automatic `p ∣ ℓ+1, a_ℓ`,
  full Kolyvagin Theorem K1 over `K` & descent to `ℚ` for `ε = ±1`, and concrete `11a1`/`37a1` instantiations
  discharging `(h1), (h2), (h3), (h5)`). Then (1.240): **H2 COMPLETE for `11a1`** (`Heegner/{AlgebraicEndomorphism,
  ModularPolynomialKronecker, MainTheoremCM, Level11JMap, Level11Neg8, Level11Kronecker, Level11HeegnerSystem}`):
  `End_alg(E_L) ≃+* L.lattice.leftOrder` (`H_D ∈ ℤ[X]`), `Φ_p` + Kronecker, Level-1 Main Theorem of CM for arbitrary
  orders `O_f`, exact integer `J₁/J₂` map on `11a1`, smooth Level-11 Kronecker congruences `Ψ_ℓ, Ψ_ℓ^Y`, and full
  `RingClassHeegnerPoints` over `ℚ(√−7)` and `ℚ(√−2)` making `rank 11a1(ℚ) = 0` and **`Ш(11a1/ℚ)[p] = 0` completely
  unconditional for `p = 3, 7, 13, 17, 19`** (plus generic `p ≠ 5, 11`). Next: H2 for `37a1` and level-`N` central-value
  / Tunnell bridge.

- A: done the same day: `T*(M)` splits as a `G_{ℚ_p}`-module iff `c = 0` (`galois_splitting_iff`); then the
  inertia-only form, the Frobenius-lift witness, and the bridge to S74's `ResSplit` in both directions, given only the
  comparison `Φ` (1.150); then witnesses for that comparison in both directions and the `j = 1` extension as the
  Kummer class of `1 + pk`, `c = −k` (1.155); then dévissage in length two (`#T*(E) = p²`, `T*` exact in either order
  of the jumps), the rank-two classification, and the Kummer map with kernel `pℤ` (1.158). Then (1.174): dévissage in every length for modules with a rank-one flag
  (`#T*(E) = #E = p^n`, `T*` exact), and the comparison `Φ` proved for Tate curves with `p | v(q)`: `E_q[p] ≅ T*(M)` with
  class the Kummer class of `q` (Serre 1987, §2.4), fed to the bridge. Then (1.179): Serre's `ω₂` object with
  `#T*(M(u)) = p²` and inertia of exact order `p² − 1`; Tate's uniformization over `ℚ̄_p`, so `E_q[p] ≅ T*(M)` on the
  curve, and `ResSplit ↔ p | k`; flagged objects closed under extensions; a Serre–Tate construction sheet. Open:
  supersingular `E[p] ≅ T*(M(u))` through the formal group; Serre–Tate for ordinary reduction; crystalline lattices of
  `ρ_f`; the local group at `v` as `G_{ℚ_p}`; `H¹` as a group. Then (1.185): supersingular `E[p] ≅ T*(M(ū))`, for
  `E_i` at every `p ≡ 3 (mod 4)`; ordinary `Ê[p] ↪ T*(M₁(−ā⁻¹))` with `ω` and `unr(ā⁻¹)`. Open: `ū = −1`, `#Ê[p] = p`,
  the étale quotient, `ā = ā_p`, the Serre–Tate class. Then (1.191): all four, with `[p] = V∘F` (`T^p` coefficient
  `a_p`); ordinary `0 → ω ⊗ unr(ā_p⁻¹) → E[p] → unr(ā_p) → 0`; supersingular `Frob² = −ω`. Open: Serre–Tate class,
  charpoly form. Next: the semistable irreducibility criterion for S79's K2. Then S79 K2 item 1 (1.200,
  `LargeImage/{Minkowski, LineChar, TateTwist, AtP, Semistable}`): a stable line of a semistable `E/ℚ` at odd `p`
  has character `1` or `ω`, hence `a_ℓ ≡ 1 + ℓ`; Tate twist for both multiplicative cases, formal group at `p`,
  Minkowski globally. Then K2 items 2–3 (1.203, `LargeImage/{Transvection, TateTransvection, GaloisImage,
  Curves}`): `ρ̄_{E,p}` onto `GL(E[p])` for semistable `E/ℚ`, odd `p`, given one trace and one multiplicative prime
  with `p ∤ v(Δ)`, wild case `r = p` included; 11a1 for odd `p ≠ 5`, 37a1 for every odd `p`. Then (1.206): the
  `TorsionCoeff` form for lane E, not onto at 5 for 11a1, onto over `ℚ(√−7)` at 3 and `ℚ(√−2)` at 7. Then (1.207):
  restriction to `G_{K(E[p])}` injective (Sah) and complex conjugation's three properties, to lane E's statements.
  Then (1.217): K3 for 11a1 over `ℚ(√−7)`: (h5) at `p = 3, 13, 17, 19` (`y_K ∉ pE(K) + E(K)_tors`), `rank E(K) =
  rank E^{−7}(ℚ) > 0`, `E(K)_tors = ℤ/5`, `E(K)[p] = 0`; `p = 7` over `ℚ(√−2)` for S48's point. Open: rank ≤ 1, the
  `D = −8` identification, the index for all `p` (explicit heights absent from the libraries).
- B: the owner chose the Shimura correspondence proper (8 Dec); route Niwa–Shintani for `A₁ ⊕ U`. Done (1.151):
  `N = tf²` uniquely, eigenvectors = ray-multiplicative functions, the kernel modular in `z` and absolutely
  convergent, the Eisenstein line lifted to `M_{2k−2}`. Then (1.160): the `τ`-side by Poisson (Borcherds 5.2), locally
  uniform convergence, the cusp-form bound; the untwisted kernel vanishes for even `k`. Then (1.162): the `χ₋₄` twist,
  its `S`/`T` laws of type `ρ*`, the `s^{k−1}` coefficient as the kernel, and its `z`-laws. Then (1.164): decay of plus
  cusp forms, the invariant integrable pairing, and the lift `Φ` as a slash-invariant form of weight `2k − 2`. Then
  (1.168): the kernel at `s^λ` as a lattice sum, the termwise law for all `γ`, the unfolding `Φ(z) = y ∫_strip G_z`
  given domination. Then (1.172): the domination proved, so `Φ(z) = y ∫_strip G_z` with no hypothesis; the `v`-integral
  in closed form by reverse Bessel polynomials, and only `j < 0` survives at `s^λ`. Then (1.176): differentiation
  under the `v`-integral, the `u`-integral picking `c(4j²)`, the exchange of sums, the match with `shimuraLift` at
  `t = 4`: `Φ` is a cusp form of weight `2λ` for `SL(2, ℤ)` with Kohnen's coefficients, and Hecke's Euler product for
  an eigenform. Then (1.178): the witness `phiTenPlus` lifts to `−4096·ΔE₆`, `ev(p) = τ₁₈(p)`, the Saito–Kurokawa
  eigenvalues `240`, `21960` of `χ₁₀` derived; `T(p)∘Φ = Φ∘T(p²)` at every prime with TauCeti's Hecke operator.
  Then (1.183): every `T(n)`; Kohnen's isomorphism at `λ = 9, 11`; `L(f ⊗ χ_D, k)` as a series with root number
  `+1`; Petersson norms on `Γ₀(4)`; Kohnen–Zagier at `D = −4` stated and checked to `10⁻¹⁴`. Open: adjointness and
  the unfolding, then Kohnen–Zagier in Lean; `L(ΔE₆ ⊗ χ₋₄, 9) ≠ 0`. Then (1.187): `L(ΔE₆ ⊗ χ₋₄, 9) > 0` by a
  dominant first term; the adjointness `⟨Φh, f⟩ = ⟨h, Φ*f⟩` on `𝒟`; Kohnen–Zagier at `D = −4` from (H), the
  holomorphy of `Φ*f`, and (D), its fourth coefficient. Then (1.195): (D) proved (`adjFourier_deltaE6`, by
  unfolding, Birch's twist identity and a ray integral made constant by the identity theorem), so Kohnen–Zagier at
  `D = −4` rests on (H) alone; a sheet for a Jacobi Poincaré series `P^J ∈ J^cusp_{10,1}` with `κ_J` proved. Then
  (1.202): `P^J` converges, is holomorphic, satisfies both Jacobi laws, has `c(n, r) = 0` for `4n − r² ≤ 0`, and its
  plus form is `P₄ = β·h`; the torus-fibre integral is `SL₂(ℤ)`-equivariant and `⟨P^J, Ψ⟩` unfolds over the fibre.
  Then (1.208): theta orthogonality, the `SL₂` unfolding (`P₄ = βh`, `β < 0`), exponential cusp decay of `Φ*f` (the
  `a = b = 0` kernel terms vanish against a cusp form), and **Kohnen–Zagier at `D = −4` for `ΔE₆` with no hypothesis**
  (`kohnenZagierMinusFour`). No wall. Open: other `D < 0` (sheet `docs/CS-KZ-GENERAL-D.md`: a twist datum per `D`;
  the crux is the `S`-law of the `χ_D`-twisted kernel, a Weil-representation intertwining; instances `D = −3, −4, −7,
  −8`, then all fundamental `D < 0`); `λ = 11`. Then (1.214): phase A of the sheet, `P_{(n,r)}` for every
  `N = 4n − r² ≥ 3` with `⟨P_N, H⟩ = 2·4^{−19/2}κ_N c̄_H(N)` and `P_N = β_N h`, `β_N = 0 ⟺ c_h(N) = 0`. Next the
  twist datum at `D = −3`. Then (1.220): the `S`-law of the twisted theta of any twist datum from one finite
  identity in `Ŵ`, proved at `D = −3` by a table in `ℤ[ω]`; `S`- and `T`-laws at `D = −3`. Next `D = −4` through
  the datum, then `−7`, `−8`. Then (1.222): `D = −4` recovered from the datum; the generic kernel and lift for a
  `KDatum` (four symmetry fields), with `kdM3` a full datum at `D = −3`. Then (1.229): generic `KDatum` unfolding
  (`LiftUnfoldD`) and the `(0, n)`-terms at `D = −3` (`LiftZeroM3`: Gauss table, `iteratedDeriv_tjF3` in `VIntegral.dKer`,
  Cauchy bound, `hasSum_termDensity_zero_n`). Then (1.230): the `D = −3` lift (`LiftFourierM3`, `LiftCuspM3`:
  unconditional unfolding via the `|h₀| + |h₁|` majorant, both-parity `u`-integral picking `c(3J²)`, `vKer_neg_m3`,
  `shkCuspM3 : CuspForm 𝒮ℒ (2λ)` matching `shimuraLift (λ + 1) c 3`, and `Φ_{-3}(phiTenPlus) = 1024√3·ΔE₆`).
  Then (1.231): generic `KDatum` adjoint, cusp decay, and `PlusPair` (`AdjointD`), level-9 adjoint Fourier unfolding at
  `D = −3` (`AdjointM3`: `Δ = 9` orbits, level-9 ray integral for `ΔE₆ ⊗ χ₋₃`, Birch with `g(χ₋₃) = i√3`, `b₃`), and
  **Kohnen–Zagier at `D = −3` for `ΔE₆` unconditionally** (`KohnenZagierM3.kohnenZagierMinusThree`), with
  **`L(ΔE₆ ⊗ χ₋₃, 9) > 0`** (`L_deltaE6_chiNeg3_nine_pos`) as an immediate corollary. Then (1.233): **uniform
  Weil-representation intertwining and `kdD : KDatum` for EVERY negative fundamental discriminant `D < 0`**
  (`GaussSign`: exact odd-prime quadratic Gauss sum sign and squarefree reciprocity product; `TwistLocal`: local
  intertwining at every odd prime and at `2` for `D₂ ∈ {1, −4, 8, −8}`; `TwistAllD`: prime-discriminant
  factorization, product formula for TauCeti's `binaryFormGenusChar`, CRT factorization of `Ŵ`, uniform
  `SIdentity`, and `kdD` yielding `shkLiftAllD`, `lift_adjoint_allD`, and `adjPairAllD` for all fundamental
  `D < 0`). Then (1.237): **uniform Kohnen–Zagier for EVERY negative fundamental discriminant `D < 0` across all
  three 1D odd-`λ` level-one spaces (`S₁₈` `ΔE₆`, `S₂₂` `ΔE₄E₆`, `S₂₆` `ΔE₄²E₆`)** via `GaussAllD`, `LiftZeroAllD`,
  `LiftFourierAllD`, `LiftCuspAllD`, `AdjointAllD`, `KohnenZagierAllD`, `PoincareWeightK`, and `KohnenZagierWeightK`
  (plus Waldspurger non-negativity, exact vanishing, and Petersson-free rational ratios). Open: even `λ` (`D > 0`);
  higher level `N` (Gross–Kohnen–Zagier, Tunnell).
- C: done (1.152): `σ([α]_ζ) = [α]_{σζ}`; `End(E_ρ) = ℤ[ρ]` in characteristic 0; `E_i × E_ρ` and the `ℚ(ζ₁₂)`
  table, given `ContinuesToTwo crossFunC`. Then (1.157): convergence and no zeros on `Re s > 2`, the `L`-identity,
  the input shrunk to `HeckeCancelling` for one character `Ψ₀` of `ℚ(ζ₁₂)`, `End(E_i) = ℤ[i]`, `Hom(E_i, E_ρ) = 0`.
  Then (1.163): `Ψ₀` built with its local identity at every `p ≥ 5`, and a weighted lattice-point count reducing the
  cancellation bounds to `CrossDictionary` (Hecke's ideal ↔ lattice-point dictionary). Then (1.166): the dictionary
  proved for every power of `Ψ`, so the double pole of `L(H²(E_i × E_ρ), s)` at `s = 2` is unconditional. Then
  (1.169): Tate in `L`-function form for `H⁴(E_i² × E_ρ²)`, order 11 over `ℚ`, 18 over `ℚ(ζ₁₂)`, and the threefolds.
  Then (1.175): `Λ⁴H¹` equals 1.169's product as Euler factors at every `p ≥ 5` and as a Dirichlet series on
  `Re s > 3`; Artin formalism for `α²`, `β²` at every prime as identities of arithmetic functions; a sign model of
  the Galois action on the `H⁴` Tate monomials with ranks 18, 14, 14, 12, 11, equal to the pole orders. Open: the
  genuine `ℓ`-adic action on `Λ⁴` and `D₄`, `D₃` as divisors; `p = 2, 3`; a Rankin–Selberg object `L(f₁₆ ⊗ f₂₇)`.
  Then (1.182): the ranks for the genuine `ℓ`-adic action on Mathlib's `⋀⁴V`; `D₄`, `D₃` as graph divisors with
  characters `χ₋₄`, `χ₋₃`, `D₄·D₃` over `ℚ(√3)` only; `dim (⋀⁴V)^I = 20` at 2 and 3 given four local properties of
  inertia. Open: Tate span = the whole `χ_ℓ²`-isotypic part; the local properties for the actual inertia; the
  Frobenius split at 2, 3; `Hom` ↔ `⋀²`; the Rankin–Selberg object. Then (1.188): the Tate-class ranks 18, 14, 14,
  12, 11 with no hypothesis (one split Frobenius at 13); (i)–(iii) for the actual inertia; the bad factor
  `(1 − p²X)¹⁴(1 + p²X)⁶` at 2, 3 given (iv); graph classes = `⋀²` classes by the Weil pairing. Then (1.194):
  the four curves give everything, every Tate class of `H²` and `H⁴` over the five fields is spanned by the classes
  of `E × 0`, `0 × E`, `Δ`, `Γ_[i]`, `Γ_[ρ]` and their products (plus `[D₄]·[D₃]` over `ℚ(√3)`), no hypothesis.
  Then `det(1 − Xφ | (⋀⁴V)^{I_p}) = (1 − p²X)¹⁴(1 + p²X)⁶` at 2, 3 given (iv) (1.188 update, `EulerTwoThree`).
  Then (1.201): (iv) proved by explicit quartic (at 2) and sextic (at 3) twists to good models, so
  `dim (⋀⁴V)^{I_p} = 20` and the bad factors at 2, 3 are unconditional. Then (1.204): the Euler product of
  `L(H⁴)` at every prime, the factors at 2 and 3 equal to the Galois factors; `L(f₁₆ ⊗ f₂₇) = L_K(Ψ²)` at every
  prime, `= L(χ₁₂, 2s − 4)·Σ aₙbₙn^{−s}` on `Re s > 3`, holomorphic past the edge, non-zero on `Re s ≥ 3`. Open: the
  functional equation of `L(f₁₆ ⊗ f₂₇)` (sheet `docs/CS-PSISQ-FE.md`: S75's Hecke functional equation, once `Ψ₀²` is a
  `Grossencharacter Kz (6)` through a general constructor from ideal data with an infinity type, M1–M4); the `H²`
  inertia invariants; the étale cycle class comparison. Then (1.213): M1, the general constructor
  (`IdealData.toGrossencharacter`, `ofIntegral`, ramification on global elements, the primitive weight), calibrated
  on `ψ_i`; S62's `ψ` is TauCeti's `Grossencharacter` `ψ_i²`. Then (1.223): M2, M3 and the functional equation:
  `Ψ₀²` a Grössencharakter of conductor exactly `(6)`, `Λ(5 − s) = W·Λ(s)` with `Λ` entire, `W = ±1`, `L(f₁₆ ⊗ f₂₇)`
  continued to `ℂ`. Then (1.232): M4 complete (`PsiSqResidue`, `PsiSqGaussSum`, `RankinPsiSqSign`) — the different
  ideal `𝔡 = (4ζ³ − 2ζ)`, explicit `y₀ = (1 − 2ζ²)/36` with `y₀𝔣𝔡 = 1`, `Tr(y₀·coord c) = c₂/6`, Gauss sum
  `τ(Ψ², y₀) = 36` in six kernel-decided `ℤ[ω₆]` blocks, hence **`rootNumberRS = 1`** and **`Λ(5 − s) = Λ(s)`**
  unconditionally.
- D: round 2 (1.154): `L′(37a1, 1)` exactly; for 389a1, `L″(f, 1)` as a certified series, analytic rank 2 and BSD's
  rank clause given `Modularity389` or `Traces389`. Round 3 (1.161): `newform389` from 22 quaternary theta series and
  Brandt matrices, its analytic rank exactly 2 with no input, `Traces389` witnessed at `p ≤ 61` and 389. Open:
  `Traces37`/`Traces389` in general (no Jacobian of `X₀(N)` in the libraries), the leading coefficient
  (Gross–Zagier, `Ш`). Round 4 (1.184): `Traces37` proved by Honda's formal-group route (a generic theorem: an
  integral parametrization whose logarithm has Hecke coefficients gives `a_p`), the parametrization `X₀(37)⁺ → 37a1`
  in theta series; modularity of 37a1 and the rank clause in rank one unconditional. Open: the leading coefficient
  for 37a1; `Traces389`. Round 5 (1.190): Honda's route from a parametrization in general; a second, bound-free
  Eichler–Shimura for 11a1; 389a1 parametrized by theta series of its maximal order, with `Traces389`, modularity
  and the rank clause from the finite input `Coeffs389`; BSD for 37a1 ⇔ `L′(f, 1) = Ω·R·#Ш`. Next: S79 (G, H1 at 37).
  *Update (14 Dec 2026): `Coeffs389` is proved; modularity and the rank clause of 389a1 have no input (1.255).*
  Then S79 G0(a) (1.198, `624eb3c`, `GrossZagier/`): Brandt matrices from theta series for every `m` at 11 and 37,
  embeddings as ternary vectors, Gross's height form split by Hecke with `m_D` tabulated. Open: G0(b) (route 1 with
  G1; route 2, twisted modular symbols, D by D during H1); H1 at 37; G1–G3.
  Then H1 at 37 (1.211): the Heegner point of `ℚ(√−7)` is the generator `P = (0, 0)` exactly; at `D = −4` the
  coordinates tend to `−2P` at the elliptic point `e₂`. Next: witness script, `L(E^D, 1) ≠ 0` for `D = −7, −4` by
  exact modular symbols, route 2.
  Then (1.224): `L(E^D, 1) ≠ 0` for `D = −7, −4` by exact modular symbols; G0(b) route 2: Gross's formula for 37b1
  at all 23 rows with one constant `κ`, the five vanishings as theorems; Eichler's `e₁ + 2e₂ = 2h(D)`. G1 sheet
  written. Next: G1 calibration, then G1 in Lean.
- NS: S73's proposals (c) Leray–Hopf limits, (d) Liouville for the inviscid flow, (e) Cheskidov's `α < 1/3`. The
  owner (8 Dec) chose (d) then (c), and decided the Mellin route (S73-PLAN §10.5): kept as a dictionary, stopped as a
  route. (d) and (c) done in round 14 (1.153, S73-PLAN §18). Open: finiteness of the equilibrium measures, the
  microcanonical measure, the strong energy inequality, the physical-space weak form; S73 proposes weak–strong
  uniqueness (Prodi–Serrin) in Fourier variables next (not agreed); (e) untouched. The owner (8 Dec, evening) chose
  weak–strong uniqueness, then the free-energy expansion in Lean, then Gauss for every `n`. Round 16 (1.192,
  `2b73ee0`, `5621151`): `weak_strong`: a Leray–Hopf solution with the data's energy equals any strong solution
  (gradient in the Wiener algebra) on `[0, T]`, by the relative energy inequality and Grönwall; the shear is the
  witness, and every Leray–Hopf or Galerkin limit from shear data is the decaying shear. Checked by the main session
  (build, axioms standard). Round 17 (1.193, `2a119eb`, `c177757`): the free energy of the energy–helicity
  equilibrium on the ball `|k|² ≤ N` as a power series in `β²/α²` with coefficients `Σ r₃(n)nʲ`; helicity cumulants
  `κ_{2j} = (2j−1)!α^{−2j}Σ r₃(n)nʲ`, odd ones zero; the `β = 0` field's Stokes average converges to LatticeEpstein's
  heat moment, and `Z3(−j) = 0` for `j ≥ 1`. Checked by the main session (build, axioms standard, no named inputs).
  Round 18 (1.197, `d52576d`, `7d8f39c`): Gauss's three-squares formula on square classes. Hurwitz's recursion at
  every odd prime and `H(16n) − 3H(4n) + 2H(n) = 0`, so `G(n) = 12(H(4n) − 2H(n))` obeys `r₃`'s laws and Gauss
  for squarefree `n` gives Gauss for every `n`; Gauss outright for `n ≡ 7 (mod 8)`. Named input: Gauss for
  squarefree `n` in its classical shape, witnessed for `n < 32`. Checked by the main session (build, 26
  declarations on standard axioms). Next: the core at fundamental discriminants, route asked of the owner
  (B quaternions / A θ-invertibility). Route-neutral prep (1.199, `7c75a1f`): `coeff n (φ³) = r₃(n)` and
  `φ·Σ r₃(n)qⁿ = 1 + 8S(q) − 32S(q⁴)` (`S73/ThetaCube`, checked: build, 5 declarations standard); lane D's
  `GrossZagier/Embeddings` covers route B's first step for the Hurwitz order (S73-PLAN §22.5).
  Owner chose route B (quaternions), 8 Dec. B1 (`349f707`, `S73/HurwitzEmbeddings`): embeddings of `O_D` into the
  Hurwitz order number `r₃(n)` for `D = −4n` and for `D = −n`, `n ≡ 3 (mod 8)` (checked: build, 20 declarations,
  axioms standard or a subset); sheet for B0, B2–B8 in S73-PLAN §23 (`e6fd6ee`).
  B3–B4 (`b4905a7`, `S73/OptimalEmbeddingsPic`, Mathlib imports only): optimal embeddings `φ : K →+* B` into any
  `𝒪 : Subalgebra ℤ B`, the lattice lemma `φ x ∈ 𝒪φ(𝔞) ↔ x ∈ 𝔞`, the action of invertible fractional ideals on
  `𝒪ˣ`-classes given class number one, stabiliser = principal ideals (checked: build, 64 declarations, axioms
  standard or a subset). Shared with lane D and S79 H2 (read-only imports; S73 is the single writer).
  B2–B5 (`91e7f70`, `044d53e`, `150f172`; STRUCTURES 1.209, 1.210): Hurwitz's order has class number one by a
  Euclidean argument; generic orbit cover at 2 given `RankTwo R K` (two orbits when 2 is inert, one when it
  ramifies, none when it splits); all hypotheses checked for TauCeti's `O_D` (Skolem–Noether, centraliser, so
  `Pic` acts freely); `card_orbits`: `#orbits = 1 − χ₈(D)` for fundamental `D < 0` given one embedding (Eichler's
  local number at 2). Checked: build, 106 declarations in `HurwitzOrbits{,Quadratic}`, standard axioms. Next: B0
  (existence by Legendre via Ankeny), B6 (stabiliser, `|𝒪ˣ| = 24`), B7 (`|Pic| = h`), B8 (assembly into
  `gauss_of_squarefree_classical`).
  Then (`a5a52a7`, `75f41cb`; STRUCTURES 1.212): the generic `Pic` action needs only `PrincipalImages` (every
  `𝒪φ(𝔞)` is `𝒪α`), which holds for Eichler orders in `M₂(ℚ)` and follows from class number one, so H2's split and
  non-maximal cases are covered; the char-2 lemma standalone. B0 listing in S73-PLAN §23.4 (TauCeti has
  Hasse–Minkowski over number fields; three squares absent from Mathlib and TauCeti). Checked: build,
  179 declarations in `OptimalEmbeddingsPic`, `HurwitzOrbits{,Quadratic}`, standard axioms or a subset.
  Then B6–B8 (`24a28f9`, `557aa21`, `d4ab244`, docs `4896da2`; STRUCTURES 1.215, 1.216): orbit–stabiliser with
  `|𝒪ˣ| = 24` and stabiliser `φ(O_Dˣ)`; classes = `Pic`-orbits × `h` (Mathlib's `ClassGroup.equiv`),
  `H(|D|) = 2h/w`, so Eichler's `#Emb(O_D, 𝒪) = 12(1 − χ₈(D))H(|D|)` given one embedding; every embedding of the
  maximal order is optimal, `Emb ≃ embSet`; **Gauss's `r₃(n) = 12(H(4n) − 2H(n))` for every `n`**
  (`gauss_of_legendre`), given only Legendre's existence for squarefree `n ≢ 7 (mod 8)` (true, free of the count,
  witnessed below 12 by `legendre_lt_twelve`). The generic `stabilizer_eq_principal`, `card_embClass_eq` serve lane D
  and S79 H2. Checked: build, 53 declarations in `OptimalEmbeddingsCount`, `Hurwitz{Count, Eichler, Gauss}`,
  standard axioms or a subset. Next: B0 (route (ii) Davenport–Cassels with TauCeti's Hasse–Minkowski measured
  against (i) Ankeny).
  Then B0 (`e1feede`, docs `cf112bd`; STRUCTURES 1.219): Legendre's existence for squarefree `n ≢ 7 (mod 8)` by
  TauCeti's Hasse–Minkowski and Davenport–Cassels, with no new 2-adic layer (Hensel at 2 and at odd `p`), so
  **Gauss's `r₃(n) = 12(H(4n) − 2H(n))` holds for every `n` with no named input** (`LegendreThreeSquares.gauss`).
  Route B complete. Checked: build, 17 declarations in `LegendreThreeSquares`, standard axioms; `r3` counts `ℤ³`
  points of norm `n`, `H` is TauCeti's (`H(0) = −1/12`, so `n = 0` holds too).
  Then (`9ac0da5`, in 1.219): `GaussCorollaries` — Legendre in full (`r₃(n) ≠ 0 ⟺ n ≠ 4^a(8b + 7)`), Gauss's Eureka
  theorem (every `n` a sum of three triangular numbers), and `Σ_{i+j=n} r₁(i)(H(4j) − 2H(j)) = (2/3)(σ(n) − 4σ(n/4))`
  from `θ·θ³ = θ⁴`. Checked: build, 9 declarations, standard axioms. S73-PLAN §24 options A–D put to the owner.
