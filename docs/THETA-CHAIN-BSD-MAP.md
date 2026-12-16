# The readable theta-lift proof of GRH, mapped onto the corpus with BSD as the lens

Written 16 Dec 2026. Reading only: no Lean written, no builds run.

## Sources and credits

- **The proof.** Levent Alpöge's Lean proof of RH and of GRH for Dirichlet `L`-functions (with Claude; see
  `https://alpo.ge/remark.pdf`).
- **The readable edition.** `lsernau/grh-lean`, folder `grh/`, Apache 2.0, at commit `72fead1` (25 Nov 2026). Its
  README says the Lean text and the documents were written by Claude, and that it follows Alpöge's method. Many steps
  use other arguments, and parts were ported from Alpöge's proof and then rewritten. It thanks colleagues at Anthropic.
- **Classical sources.** Each row below names the classical sources that the file heads cite, as `INDEX.md` lists
  them. Among them: Rallis; J.-S. Li; Kudla; Gan–Qiu–Takeda; Shimura; T. Yang; Harris–Li–Skinner; Finis; Prasanna;
  Coates–Liang–Sujatha; Katz; Ribet; Bellaïche–Chenevier; Mazur–Rubin; Kriz–Nordentoft; Hida; Bertolini–Darmon;
  Chida–Hsieh; Rubin (Gauss sums, Euler systems); Coates–Sinnott; Mazur–Wiles; Greither; Darmon–Diamond–Taylor;
  Wiles; Chowla–Selberg; Gross; Kronecker; Siegel; Weil; Borel.
- **This map makes no novelty claims.** "Corpus has" means a Lean statement in our worktree. "Lacks" means a search
  found nothing; each search is recorded in §5.

## What was read

- **The readable edition, read through `gh api` only** (nothing cloned or saved):
  - `GUIDE.md`, `README.md`, `INDEX.md` (all three tables), `CONTENTS.md` (titles of every `New` file);
  - the heads of about 40 files in `New/OneLift/HeckeValues`, `New/Congruences/{Selmer,FirstOrder,…}`,
    `New/Determinant/{Norms,Exchange}`, `Lib/SiegelWeil`, `Lib/Weil`, `Lib/Cyclotomic`, `Lib/ClassField`,
    `Lib/GaloisRep`, `Lib/PadicHodge`, `Lib/CM`, `New/Derivatives`, `Lib/Adelic`, `Lib/DiscreteSeries`;
  - three statements in full: `exists_ne_zero_algPart_eq_mul_L`, `exists_anticyclotomic_twist` with `IsSmallTwist`,
    and the structures `SelmerDatum` and `IsKolyvaginSystem`.
- **Our worktree:** `/home/rms/Math/.claude/worktrees/deep-run/formal-workshop` (HEAD `1da0213`).
  - Docs: `docs/RH-ROUTE.md`, `docs/VOLUMES-PACKAGE.md`, `docs/S79-HEEGNER-PLAN.md`, STRUCTURES 1.285–1.314, and
    tasks T001, T002 and T018.
  - Heads of `GrossZagier/`, `GaloisSelmer/`, `Kolyvagin/`, `ShimuraKohnen/`, `TernarySplit/`, `Siegel/`, `S65/`.
- **TauCeti at our pin** `0ebf08ec` (`main-2026-12-01`), in
  `/home/rms/Math/formal-workshop/tau-track/.lake/packages/TauCeti`:
  - all 38 modules of `NumberTheory/ThetaLift/`, and the list of the 92 modules in
    `NumberTheory/LFunctions/Zeros/OneSidedBound/`;
  - the heads of the ported files that matter for BSD (§2(e)).
  - **868 TauCeti files cite `grh-lean`.** A script mapped each to the readable-edition files it names. The map is in
    `/tmp/claude-1000/s/760307034185/scratchpad/tauceti_grh_map.txt`.

---

## 1. The readable proof, folder by folder

The setting throughout: a CM field `E = K(ζ)` with `K = ℚ(√−d)` and `d ≡ 7 (mod 8)`; definite hermitian spaces over
`E` of rank about `x⁵`; a chain of about `√x` theta lifts between them; and anticyclotomic (`U(1)`) twists. The
argument is asymptotic in `x`.

Verdict key: **Has** = the corpus or TauCeti has the step; **Special** = it has a special case (named); **Lacks**.

### 1.1 `New/Reduction`: from a one-sided bound to the zeros

| Step (file) | What it proves | Corpus / TauCeti | Verdict |
|---|---|---|---|
| `Zeros/PrimeError`, `Zeros/Criterion`, `Zeros/PrimeNumberTheorem` | A weighted prime-sum remainder `R_q` has poles at the zeros of `L(s, χ)`. A one-sided bound `R_q(x) ≤ x^{−1/2+ε}` therefore excludes zeros in `re s > 1/2` (after Landau and Suzuki). The PNT for `R_q` is used at the second cut-off. | TauCeti: `LFunctions/Zeros/OneSidedBound/Criterion.lean` (`LFunction_ne_zero_of_primeRemainder_le`) and 91 sibling modules. Corpus: the explicit formulas of S75; RH and GRH enter as hypotheses (`docs/RH-ROUTE.md` §1). | Has (TauCeti). Not BSD. |
| `Lattices/Heights`, `Lattices/TwistedLattice`, `Lattices/Colength` | The height of a family of numbers over all places, the product formula, and twisted lattices with an index and a covolume (after Bost, Gaudron, Bombieri–Gubler). `covolume_add_index_nonneg` is the product formula for a Gram determinant. | TauCeti: `Height/RatioProducts`, `Height/GramOperators`, `GeometryOfNumbers/Covolume/Completion`. Corpus: nothing of this form. Néron–Tate heights come from TauCeti's `CanonicalHeight/*`, which is a different object. | Has (TauCeti). Not BSD. |
| `Data/*` | Admissible parameters exist at every large `x`: a Behrend-type sparse set of places, primes in windows, and the level `N`. | TauCeti: `OneSidedBound/AdmissibleData`, `Sparsity`, `SparsePlaces/*`, `ThetaLift/AuxiliaryPrimeWindows`. | Has (TauCeti). Not BSD. |
| `PrimeSums`, `IntegralTargetForms`, `ShortAndEnough` (Theorems A, B), `MainInequality`, `OneSidedBound` | Theorem A: the projected Poincaré series has short lifts and small index. Theorem B: few translates span the target. With Theorem C these give the main inequality, then `grh`. | TauCeti: `ShortForms`, `Spanning`, `MainInequality`, `FromMainInequality` (the final theorem had not landed at our pin, per `RH-ROUTE.md`). | Has in part (TauCeti). Not BSD. |

### 1.2 `New/Derivatives`: derivatives of theta functions that count primes

| Step | What it proves | Corpus / TauCeti | Verdict |
|---|---|---|---|
| `Divisibility/*` | The jets `P(∂)F(0)` of a series in normal form, taken along products of minors, have a predicted `p`-adic divisibility up to an error (Legendre's bound, couplings, charges). | Corpus: the Serre derivative and `ϑ′(0) = −2πη³` (E₈/Siegel base) are different objects. TauCeti: `OneSidedBound/JetExcess`, `JetSize`, `JetScale/*`. | Lacks in the corpus. Not BSD. |
| `FormalGroup/*`, `Sharpness/*` | For CM lattices with CM by `ℚ(√−d)`, `d ≡ 7 (mod 8)` (Gross's `ℚ`-curves), at a non-split `p`: the theta function is integral up to one exponential factor (`New.CMLattice.exists_exponent_tsum`). Taylor coefficients reach Katz's rate `γ_p = 1/(p−1) − ρ_p` (`New.CMLattice.katz_divisibility_limit`), and the bound is sharp. | Corpus: none for CM formal groups at inert `p`. `FontaineLaffaille/SupersingularFormal` treats supersingular formal groups of non-CM curves. TauCeti: `RingTheory/PowerSeries/Cubic` (ported). | Lacks. Relevant only to CM curves (composite conductor). |
| `Vacuum/*`, `Field/*` | The integral vacuum `θ°`, tight frames, and the Weil data of `E`. | TauCeti: `ThetaLift/StandardData`, `CMField/HeisenbergDatum`, `CMField/UnitaryGroup/FiniteVacuum`. | Has (TauCeti). Not BSD. |

### 1.3 `New/UpperBound`: a composite lift

| Step | What it proves | Corpus / TauCeti | Verdict |
|---|---|---|---|
| `Kernels/*` | Theta kernels between definite unitary spaces are rationally equivariant and integral, with sizes bounded. Galois conjugates of jets of CM theta functions are computed. | Corpus, special case: theta series of definite quaternary lattices (`Siegel/EvenQuatGram.thetaForm`, weight 2 on `Γ₀(N)`) and the Brandt theta data (`TernarySplit/BrandtTheta`, 1.310–1.312). These are lifts from `O(4)` to `SL₂`, not unitary-to-unitary. | Special. |
| `Objects/*` | Descent pairs, source and target forms, labels (Green's characters of `GL_r(𝔽_q)`), chains of lifts, the Poincaré map. | TauCeti: `CMField/UnitaryGroup/*` (43 ported files), `ThetaLift/LiftDiagram`, `Rank/*`. Corpus: nothing on unitary groups (grep: "unitary group" 2 files, both unrelated). | Has (TauCeti). |
| `Seesaw/*` (`D.seesaw_identity`) | An iterated seesaw. On ramified source forms, the lower chain composed with the Poincaré series equals `c ≠ 0` times a composite lift, with one `c` for all twists. The file says it does not show that the composite is nonzero. Its sources are B. Wang, Gomez–Zhu, Gan–Ichino; related work Gross (algebraic modular forms), Hsieh–Namikawa. | Corpus: grep "seesaw" → 0 files. Garrett's pullback (`S65/GarrettSumRule`) and Böcherer/Yoshida (`GrossZagier/YoshidaGenusTwo`, `OrbitalBocherer*`) are relatives in `Sp₄`. TauCeti: `Lib/Weil/Seesaw` is not ported (no map entry). | Lacks. |
| `Divisibility/*`, `ElementaryDivisors/*` | The `p`-adic divisibility of the composite lift at each prime, including `p = N`. Elementary divisors of scaled Hecke operators come from Stepanov's count and a root lemma (after Bombieri; Green, Benson–Doty). | TauCeti: `ThetaLift/FrobeniusCycle/*` (root lemma), `HeckeTransfer`, `UpOperator`, `TypePrimeExceptions`. Corpus: none. | Has (TauCeti). Not BSD. |
| `Size/*` | Archimedean sizes, class counts and numerical inequalities. | TauCeti: `ThetaLift/*Budget`, `OneSidedBound/*`. | Has (TauCeti). Not BSD. |

### 1.4 `New/Spanning`: a second moment

| Step | What it proves | Corpus / TauCeti | Verdict |
|---|---|---|---|
| `SecondMoment/*`, `Unfolding/*`, `RemainingTerms/*`, `MainTerm/*`, `Frames/*`, `Bessel/*` | A Petersson-type second moment of translated Poincaré series on `U(p, q)`. It uses Bessel functions at real places, unfolding over Bruhat cells, Kloosterman sums and a global sieve (after Petersson, Kuznetsov-type literature, Jacquet, Y. Liu). Few translates span almost all target forms. | Corpus, special case: Poincaré series and unfolding at level one in the Jacobi and plus-space settings (`ShimuraKohnen/PoincareUnfold`, `LiftUnfold`, `KohnenZagierWeightK`), and Rankin–Selberg unfolding at every level (`GrossZagier/RankinSelbergOne`). Level-`N` Poincaré series are open as T001. | Special (`SL₂`, level one). |
| `Multiplicities/*` | Hecke eigensystems have equal multiplicities on the good forms of `W_j` and `Y₀`, which differ only in their signs at the real places. The proof is a simple trace formula (Harris–Labesse, Labesse). | Corpus: none. Jacquet–Langlands at prime level appears only through Brandt eigenlines matched to newforms coefficient by coefficient (1.312). | Lacks (we have per-level certificates instead). |

### 1.5 `New/Determinant`: the lower bound

| Step | What it proves | Corpus / TauCeti | Verdict |
|---|---|---|---|
| `Norms/AdjointThetaLift` | The descent is the adjoint of the lift `Θ_W` from `W_j` to the definite `V_j`. `Θ_W` is injective, and its Gram form is a twist-free constant times an explicit count times a sum of Rallis terms (Rallis 1984, 1987; J.-S. Li 1992). | Corpus, special case: adjointness of the Shimura–Kohnen lift and its kernel (`ShimuraKohnen/LiftAdjoint`, `AdjointValue`), and the Petersson norms of Kohnen–Zagier (`PeterssonNorms`, `KohnenZagierAllD`: `c(|D|)²/⟨h,h⟩ ∝ L(f ⊗ χ_D, k)/⟨f,f⟩`). Grep "Rallis" → 0 files. | Special (Shimura–Waldspurger in place of a unitary Rallis formula). |
| `Exchange/*` (`Exchange.exchange_identity`, `OneSquare`) | Theta integrals over `U(V)` and `U(V′)` of complementary ranks agree on matched ramified data up to `c ≠ 0`. `‖c‖²` is a fixed number times conductor norms and squared partial `L`-values at `1, …, e`; one factor is not computed. Around a square, two paths of lift and transposed lift agree up to `κ/c`. `κ` is not computed and is not shown to be nonzero. Sources: Snitz, Erez, Gan–Qiu–Takeda, Kudla's seesaw, Chan, He. | Corpus: nothing (grep "Kudla" → 6 files, all Gross–Kudla–Schoen cycles in `Zeta12/`). | Lacks. |
| `Chain/*` | Norms along the chain, injectivity of `ι_ϑ`, and the volume of the chain as a product of volumes of single lifts (after Gan–Qiu–Takeda Thm 1.3, Bruinier–Funke). | TauCeti: `Height/RatioProducts`, `Analysis/InnerProductSpace/{Gram/ChainRatio, ArrowTriangle/*}`. | Has in part (TauCeti). Not BSD. |
| `Twist/*` (Theorem C), `AuxiliaryForms/*` | Integral forms are long. Auxiliary forms complete a basis; periods are transferred along grid paths. | TauCeti: `Combinatorics/GridPath/*`, `ModularForms/ThetaLift/WeilIdele/FlipDenominator`. | Has in part (TauCeti). Not BSD. |

### 1.6 `New/OneLift`: one lift and Hecke values

| Step | What it proves | Corpus / TauCeti | Verdict |
|---|---|---|---|
| `HeckeValues/CharacterLift`, `CharacterLiftNorm`; `Lib/SiegelWeil/RallisInner/SharpData` | For an anticyclotomic character `ν` of `U(1)` and `z ≥ 2`, the theta lift of `ν` from `U(1)` to the definite `U(2z)` has squared norm equal to an explicit multiple of the partial Hecke `L`-value `L(z, ν⁻¹)`, by Rallis' inner product formula for sharp data. The lift is integral, and its Galois conjugates are lifts of the conjugate characters (`New.LValueData.inner_trivialLift_self_eq_L`, `New.vacuumSum_eq_L_div_eulerProd`, `New.LValueData.map_trivialLift`). Sources: Shimura 1975; T. Yang 1997; Harris–Li–Skinner 2005; Finis 2006. | Corpus, special cases of "an `L`-value is a squared period":<br>• Gross's formula `√|D|·L(f,1)·L(f⊗χ_D,1) = c·⟨f,f⟩·m_D²` at 11 and 37 (`GrossZagier/GrossDefiniteFormula`), with the uniform inputs at every level (`RankinSelbergOne`, `GrossTraceAllD`);<br>• Tunnell (`CentralValue32/TunnellAllN`);<br>• Kohnen–Zagier (`ShimuraKohnen/KohnenZagierAllD`).<br>These are `GL₂ × GL₁` central values; the readable edition's are `GL₁` values over a CM field. TauCeti: only `ThetaLift/SharpData/Matrix` (the algebra of sharp functions). | Special. |
| `HeckeValues/TwistedRatio` | `algPart` is positive and equals `A · L(z, (νϑ)⁻¹)` (`exists_ne_zero_algPart_eq_mul_L`). Here `∃ A ≠ 0` is not computed, so only ratios of twisted to untwisted values are used (`ratio_eq_algPart_div`). | As above. | Special (we have exact constants). |
| `HeckeValues/AlgebraicPartIntegrality`, `AlgebraicPartSize`, `CentralAction`, `TwistedValueHeights` | An integer multiple of `algPart` is integral away from the twist's modulus and is one group-ring element for all twists (`isIntegralMeasure_integralAlgebraicPart`). Archimedean bounds hold. The `ℓ`-adic valuation of the inverse ratio is bounded through a test form and the denominator bound of `New/Congruences` (`heightLe_inv_ratio`). Related work: Prasanna 2006; Coates–Liang–Sujatha 2010 after Katz; Y.-S. Lee 2024. | Corpus: none at the level of `ℓ`-adic valuations of `L`-value ratios. Our `L(E,1)/Ω` are exact rationals (1.286, 1.313). | Lacks (and not needed in this form). |
| `HeckeValues/PeriodAtOne` | At `z = 1`, the value comes from the period of a determinant theta kernel on `U(2)`. Adding a prime multiplies it by `∏(1 − q^l X)`. | Corpus, special case: Gross points and the toric period `m_D` (`GrossPoints11`, `GrossPoints37`). | Special. |
| `LiftVolumeHeight`, `TestedForms`, `ComparisonOperator/*`, `FalseLifts/*` | The cost of one lift, as a height bound for `Z_j(1)/Z_j(ξ^j)`. Three exchanges, gluing maps, and periods of false lifts by a tower of descents (Böcherer–Dummigan–Schulze-Pillot; Ginzburg–Jiang–Soudry; C. Wu). | TauCeti: `Analysis/InnerProductSpace/Projection/*`, `RepresentationTheory/GroupAlgebra/OrthogonalIdempotent`, `LinearAlgebra/.../EmbRowStabilizer`. Corpus: Yoshida lifts and Böcherer sums (`GrossZagier/YoshidaGenusTwo`, 1.304–1.306) are genus-2 relatives. | Lacks the unitary version. |

### 1.7 `New/Congruences`: congruences, Selmer groups and Galois representations

| Step | What it proves | Corpus / TauCeti | Verdict |
|---|---|---|---|
| `GaloisRepresentations/*` | Lifts give "main summands": `ℓ`-adic conjugate self-dual representations of `G_E` with conditions on Hodge–Tate jumps. They are attached to Hecke eigensystems along most Frobenii (Rallis 1982; Khare–Larsen–Savin). | Corpus: `GaloisSelmer/DeligneBridge` takes Deligne's `ρ_f` as a cited input. For curves the corpus uses Tate modules. TauCeti (ported): `AbsoluteGaloisGroup/MostFrobenii/{Basic,Density,Charpoly}`, `CMField/UnitaryGroup/SplitHecke/Polynomial`. | Has (TauCeti: the filter and trace comparison). |
| `FirstOrder/RibetMethod`, `RibetElement`, `RibetMatrices`, `RibetLemma`, `FittingBlock` | Ribet's method for conjugate self-dual representations in higher rank. Amitsur's formula, Ribet's polynomial, and Ribet's element for a matrix of tied rows (Ribet 1976; Bellaïche–Chenevier 2009; Dasgupta–Kakde–Silliman–Wang). | Corpus, special case: rank 2, Eisenstein congruences (`GaloisSelmer/RibetClass`, `RibetSelmerOrder`, `RibetDelta`: `Δ` mod 691, `5.4.a.a` mod 13). TauCeti (ported): `LinearAlgebra/Matrix/Charpoly/Ribet` (`AlgHom.exists_ribet_polynomial`), `RepresentationTheory/GroupAlgebra/RibetElement` (`TauCeti.exists_ribet_element_of_tied_rows`, `…_of_blocks`), `GroupCohomology/Cocycle/Ribet` (`TauCeti.ribetCocycles`), `Charpoly/Amitsur`, `RingTheory/TraceFunctional/*`. | Special (corpus); Has (TauCeti). |
| `FirstOrder/TrianglePrimes`, `AuxiliaryPrimeTie`, `TiedTraces`, `TraceRelations`, `DenominatorBound` | Taylor–Wiles places with prescribed Frobenii; operators at auxiliary places; local defects. `denominatorLe_clearingBound`: if the twisted main summands have short Selmer groups, an operator of bounded `ℓ`-adic valuation clears the denominators of the projection to the lifts. This is a congruence-number bound. | Corpus: none. TauCeti: `RepresentationTheory/NormDeformation/*`, `GroupCohomology/TameRelation`, `FittingIdeal/TriangleCost`, `ThetaLift/CyclotomicSeparation`. | Has in part (TauCeti). |
| `Selmer/SelmerData`, `Count`, `Mirror`, `OneSystem`, `Descent`, `Untied`, `Line` | Selmer modules of cocycles with "tied" local conditions at Chebotarev primes. The descent adds primes until the tied Selmer groups are short. Reciprocity at conjugate primes bounds the dual. One matrix over `O[X]` presents all twisted Selmer modules (Fakhruddin–Khare–Patrikis; Mazur–Rubin; Darmon–Diamond–Taylor). | Corpus: `GaloisSelmer/Selmer` (`selmerH1` for characters) and the Kolyvagin Selmer groups of `Kolyvagin/` over TauCeti's `SelmerStructure`. TauCeti (ported): `GroupCohomology/Cocycle/SelmerModule` (`TauCeti.cocycleSelmerModule`), `{Group,Cont}Cohomology/Sah`, `RestrictedRamification/UniformVanishing`, `DiscreteValuationRing/{KernelLength,Length}`. | Special (corpus); Has the foundations (TauCeti). |
| `Selmer/RootsOfUnity`, `GeneralTheorem`, `TwistingTheorem`, `MainSummands` | One finite-order anticyclotomic character `ψ`, ramified at new primes, such that for its first `m` powers all twisted Selmer groups have length at most `β_T + ε`, and the Stickelberger elements have valuation at most `β + ε` (`New.Selmer.exists_anticyclotomic_twist`, `IsSmallTwist`). Sources: Mazur–Rubin; Kriz–Nordentoft; Hida. | Corpus: none (grep "anticyclotomic" → 0). TauCeti (ported pieces): `RingTheory/RootsOfUnity/ValuationAverage`, `Polynomial/Gauss/Valuation/*`, `Padics/AlgebraicClosure/*`. | Lacks. |
| `Selmer/ClassSums`, `StickelbergerSystems`, `StickelbergerLine`, `LValueSystems` | Twisted Hecke `L`-values are interpolated by integral group-ring elements `Θ_Q ∈ O[Cl_Q]` with norm relations (Euler factors when a place is added). Sources: Katz 1978; as theta elements, Bertolini–Darmon 1996 and Chida–Hsieh 2018. | Corpus: Gross points and their toric periods at 11 and 37, without ring-class-field levels or norm relations. | Lacks. |
| `LocalLoss/*`, `Lifting/*` | The loss above `ℓ`: crystalline cocycles, a Tate-dual bound, and lifting crystalline extension classes in large weight. Kisin modules, Kummer charts and cup-product exponents are worked over unramified `ℚ_p` with `p ≥ 5`. Sources: Gao–Liu, Iovita–Marmora, Čoupek–Gazaki–Marmora, Le–Le Hung–Levin–Morra. | Corpus: `FontaineLaffaille/` (31 files: rank one and two, Serre's `ω`, finite flat condition at `p`), which suffices for Hodge–Tate weights `{0, 1}`. TauCeti (ported): `Padics/Complex/HodgeTate/*`, `RingTheory/Perfectoid/*`, `WittVector/*`. | Special (weights 0, 1). |
| `FitTwistsExist` | All data have regular families of `m`-fold twists. | – | Not BSD. |

### 1.8 `New/Appendix`

| Step | What it proves | Verdict |
|---|---|---|
| `DiscreteSeries/*` | Lower bounds for periods of discrete series with a large gap, by Laplace's method (Nelson–Venkatesh). | Lacks. Not BSD. |

### 1.9 `Lib`: the background theories (495 files)

| Theory (files) | What it proves | Corpus / TauCeti | Verdict |
|---|---|---|---|
| `Lib/SiegelWeil/Formula/WeilRange` (`New.SiegelWeil.siegel_weil`), `OneVector/SiegelClassSum` (`siegel_weil_one_vector`, `classSum_eq_mul_normDensity`), `Mass` (`classSum_card_norm_one_eq_mass`, `abs_log_mass_ratio_sub_le`) | Siegel–Weil in Weil's convergent range for unitary groups over CM fields, with Siegel sets. Siegel's formula for representing a number by a hermitian form of rank ≥ 3. One step of the mass formula, with an error term. Sources: Weil 1965; Borel 1963; Siegel 1935. | Corpus, special case: Eichler's identity, that the genus average of the quaternary theta series equals the level-`p` Eisenstein series, is proved at 14 levels (1.310, 1.312). The uniform mass formula is in progress (`deep/mass-formula`). Gauss's three squares is V4. TauCeti (ported): `CMField/UnitaryGroup/NormOneVectors`, `Global/Adeles/IdealZeta`, `Analysis/Fourier/ClassGaussSum`. | Special. |
| `Lib/SiegelWeil/RallisInner/{Doubling, SharpData}` | Rallis' inner product formula by doubling in Weil's range, and injectivity when the target rank exceeds twice the source rank. | Corpus: grep "Rallis" → 0. TauCeti: `SesquilinearForm/Doubling/{Basic, Siegel/*}` (the doubled space and its Siegel parabolic), `ThetaLift/SharpData/Matrix`. | Lacks (corpus); TauCeti has the set-up only. |
| `Lib/Weil/*` (Fock, Schrödinger and mixed models; `Seesaw.seesaw_periods`; `CompactLift/DefiniteThetaLift`; `DualPair/KernelLaws`, `GaloisLaw`) | The adelic Weil representation for unitary dual pairs, the seesaw of periods, and theta lifts between definite groups as class sums of jets. | Corpus: Weil representation for `Mp₂`/`SL₂` codes and theta functions (`Braiding/*` and others; grep "Weil representation" → 24 files); `Fock` 2 files (`S52`). TauCeti (ported): `RepresentationTheory/Heisenberg/Schroedinger`, `CMField/UnitaryGroup/{SchrodingerModel, WeilData}`, `Algebra/Lie/GeneralLinear/Oscillator/*`. | Special (`SL₂` only, in the corpus). |
| `Lib/Adelic/*` (algebraic modular forms, Hecke class sums, reduction theory, trace formula) | Algebraic modular forms on definite unitary groups (Gross 1999), their finite dimension and Hecke eigenbases. Adelic reduction theory. A simple trace formula for unitary groups that differ at real places (Labesse; Arthur–Clozel). | Corpus, special case: Brandt modules for `B_{p,∞}` at 13+ levels (`TernarySplit/Q{p}*`, `BrandtEigenline`, 1.312), `QuaternionBrandtSystem`. TauCeti (ported): `CMField/UnitaryGroup/AlgebraicModularForm` (Gross's algebraic modular forms with any level `(K, χ)`), `/Neighbor`, `/PrincipalLevel`, `/WeakApproximation`. | Special (corpus: quaternion, trivial weight). |
| `Lib/Cyclotomic/Kolyvagin/DerivativeCocycles`, `ReciprocityComponentBounds`, `OddSha`, `Stickelberger`, `Voronoi` | Kolyvagin's derivative classes for the Euler system of Gauss sums, for any finite set `P` of primes and every `S ⊆ P`, with values in `O/ℓⁿ` (`New.OddPart.IsKolyvaginSystem`, `exists_isKolyvaginSystem`). Reciprocity at `q ≡ 1`. Stickelberger annihilation (`nsmul_component_eq_zero`). For large `ℓ`, `v_ℓ(X) + 1` Galois elements detect the component (`exists_detecting_points_component`). One explicit `X` bounds the length of a model of the odd part of `Ш¹` at every `ℓ` (`New.exists_length_shaOdd_le`). Sources: Rubin (Texel 1989; Euler Systems III.4); Coates–Sinnott; Mazur–Wiles; Greither. | Corpus: Kolyvagin K1 for Heegner points, depth two (`n ∈ {1, ℓ, ℓ₁ℓ₂}`), `p`-torsion (`Kolyvagin/KolyvaginArgument.sel_eq_span`, `Kolyvagin/Main`, 1.205–1.225, 1.289). TauCeti: `KolyvaginDerivative`; ported from these files only `Cyclic/DiscreteLog`, `Padics/PrimitiveRootModEq`, `Bernoulli/*`, `DirichletCharacter/Voronoi/*`. | Special (corpus: depth two, `p`-torsion, Heegner points). |
| `Lib/ClassField/*` (global and local CFT, `Chebotarev`, `Grunwald`, `GreenbergWiles/CocycleCounts`, `LocalDuality/*`, `GaloisCohomology/TateIndexFormula`) | Class field theory with Albert–Brauer–Hasse–Noether and the existence theorem. Chebotarev in existence form. A Greenberg–Wiles-type upper bound on trivialised cocycles without local duality. Local duality for crystalline cocycles. | TauCeti: its own CFT, local Tate duality and Chebotarev (113 files mention Chebotarev), and `ContCohomology/CocycleCount`. The corpus uses these in K1. | Has (TauCeti). |
| `Lib/GaloisRep/*` (pseudocharacters, `Main/{OddRank, AllRanks, ThetaLift, SelmerModules, DivisibleSelmerModules}`, `BaseChange/*`, `TaylorWiles`) | Galois representations for eigenforms on definite unitary groups over CM fields with `μ₅₀₄₀`, attached along most Frobenii only. Pseudocharacters. Selmer modules of cocycles. Cyclic base change of prime degree. | TauCeti (ported): `TraceFunctional/*`, `Character/TraceIdentities`, `Semisimple/*`, `MostFrobenii/*`, `Cocycle/SelmerModule`. Corpus: Tate modules of curves; `DeligneBridge` as a cited input. | Has the foundations (TauCeti). |
| `Lib/PadicHodge/*`, `Lib/PadicComparison/*`, `Lib/Cohomology/*`, `Lib/Shimura/*` | Fontaine's period rings, Bloch–Kato `H¹_f` (`New.Period.crysCocycles.finrank_eq`), Kisin modules, crystalline comparison with good reduction. Étale and Hodge cohomology, Woods Hole. PEL Shimura varieties for `GU(1, n−1)` and Eichler–Shimura. | Corpus: `FontaineLaffaille/` and the explicit modular parametrisations (no Shimura varieties). TauCeti (ported): `Perfectoid/*`, `HodgeTate/*`, `AbelianScheme/BaseChange`. | Special (corpus: weights 0, 1). |
| `Lib/CM/*` (`ChowlaSelberg`, `KroneckerLimit`, `FormalGroup/*`, `Integrality/*`, `Sigma/*`) | For `K = ℚ(√−d)`, `d ≡ 7 (mod 8)`: the class number is odd, `ζ_K = ζ·L(χ)`, Kronecker's limit formula and Chowla–Selberg. The main theorem of CM for torsion translates of `θ` (`New.CMLattice.complex_multiplication_theta`), with the adele not identified with the Artin map. Integrality of Weber invariants and of Siegel functions. CM formal groups as Lubin–Tate groups. | Corpus: `S73/ChowlaSelbergHeegner`, `Heegner/MainTheoremCM`, `Heegner/AlgebraicEndomorphism`, `HeegnerDenom/SingularModuli`. TauCeti (ported): `Quadratic/ChowlaSelberg` (`chowlaSelberg_classMean`), `DedekindEta/LimitFormula`, `Elliptic/CMLattice`, `Elliptic/Weierstrass/HalfPeriod`, `AppellHumbert/*`. | Has / Special. |
| `Lib/Analytic/*` | Pólya–Vinogradov, the zero-free region, a Tauberian theorem, quadratic-twist zero density, Landau's lemma. | TauCeti: largely present (Dirichlet `LFunction` folders). | Has (TauCeti). Not BSD. |
| `Lib/DiscreteSeries/*`, `Lib/GLn/*`, `Lib/LocalGL/*` | Discrete series of `U(p, q)` (Flensted-Jensen, Harish-Chandra), and the proof that coefficients of integrable discrete series are cusp forms (`DiscreteSeries/CuspKernel`). Schur modules and branching. Green's characters, Iwahori–Hecke algebras, Satake. | Corpus: none. TauCeti (ported): `Lie/GeneralLinear/*`, `AlgebraicGroup/GeneralLinear/Weight/*`. | Lacks (corpus). Not BSD. |

---

## 2. For BSD, ranked by usefulness

None of the readable edition concerns elliptic curves as Weierstrass curves. A code search for `WeierstrassCurve`,
`Heegner`, "Gross–Zagier", "holomorphic projection", "Brandt" and "incoherent" in `grh/src` returns 0 each. Its
`L`-values are `GL₁` Hecke values over CM fields. Its Selmer groups are those of conjugate self-dual representations
with a scalar inertia element. Its Siegel–Weil formulas are values in the convergent range, not derivatives. What it
offers BSD is mostly infrastructure and templates. The ranking:

1. **Full-depth Kolyvagin derivative classes and the length bound** (`Lib/Cyclotomic/Kolyvagin/*`, `OddSha`; not
   ported).
   - The corpus's K1 is depth two, `p`-torsion, with `y_K ∉ pE(K)` (`KolyvaginArgument.sel_eq_span`).
   - "Kolyvagin at every `p`" and the group structure of `Ш[p^∞]` need Kolyvagin's inductive argument: classes
     `κ_S` for every `S ⊆ P` with `O/pⁿ` coefficients, and a length bound by detecting elements.
   - These files do exactly this for the Gauss-sum Euler system, after Rubin. The classes are `κ_S` for every
     `S ⊆ P` (`IsKolyvaginSystem`); the Frobenius-to-inertia relation is the field `exists_mem_inertiaGroup_eq`; the
     length bound is `exists_detecting_points_component`; the GL₁ analogue of "`#Ш` bounded by an `L`-value" is
     `exists_length_shaOdd_le`.
   - The arithmetic input differs. Heegner points replace Jacobi sums, and the Heegner relations at depth `n` stay
     the hypotheses of our `RingClassHeegnerPoints` interface. The induction and bookkeeping are the transferable part.
2. **Lengths and Fitting ideals of finite `O`-modules** (TauCeti, usable now).
   - **Statements.**
     - `isLeast_length_ker` (`RingTheory/DiscreteValuationRing/KernelLength`): the length of a matrix kernel on
       `(O/a)^k` is the least valuation of a maximal minor;
     - `length_ker_eq_addVal_det`, `length_orthogonalBilin` (`DiscreteValuationRing/MatlisDual`);
     - `exists_mem_minorsIdeal_addVal_eq_length` (`FittingIdeal/Length`);
     - `TauCeti.cocycleSelmerModule` with its `O/a` versus `(K/O)[a]` comparison
       (`GroupCohomology/Cocycle/SelmerModule`).
   - **Use.** The group structure of `Sel_{p^∞}` and `Ш[p^∞]` from explicit presentations. For 571a1, `Ш[2] ≅ (ℤ/2)²`
     and `Ш[2^∞] = Ш[2]` (T018 stage 4) come from descent matrices; these give lengths and Smith forms in Lean.
3. **Most Frobenii, trace comparison and pseudocharacters** (TauCeti, usable now).
   - **Statements.**
     - `TauCeti.GaloisRep.mostFrobenii`, `instNeBotMostFrobeniiAt`;
     - `charpoly_eq_of_mostFrobeniiAt_approx`, `trace_eq_of_mostFrobeniiAt_approx`;
     - `LinearMap.exists_algHom_trace_eq_of_trace_identities`.
   - **Use.** Comparing `ρ̄_{E,p}` with a mod-`p` Brandt eigensystem, or `ρ_{E,p}` with a modular form, by traces on
     a density-one set: VOLUMES V5, Serre's letter, and the bridge to the external semistable modularity theorem.
4. **Ribet's method** (TauCeti, usable now).
   - **Statements.** `AlgHom.exists_ribet_polynomial`, `TauCeti.exists_ribet_element_of_tied_rows_of_blocks`,
     `TauCeti.ribetCocycles` with `exists_submodule_injOn_fst_of_mem_ribetCocycles`.
   - **Use.** It gives lower bounds for Selmer groups from congruences. This is the direction opposite to Kolyvagin:
     `L`-value divisibility implies Selmer classes (Ribet; Skinner–Urban in the `GL₂` case). It generalises
     `GaloisSelmer/RibetClass` beyond rank 2 and to families.
   - **Where it would enter BSD.** A lower bound on `Ш[p]` from `ord_p(L/Ω) > 0` with no descent. Not needed on the
     current rank-0 road, where `Ш[p] = 0` is proved directly.
5. **Sah's lemma, generic** (TauCeti, usable now). `TauCeti.ContCohomology.res_injective_of_smul_eq` and
   `subsingleton_H1_of_commute` state K1's step C5 in general. The corpus already proves its own case
   (`LargeImage/SahRestriction`, 1.207), so the gain is a simplification.
6. **Hecke `L`-values as squared norms, and their valuations** (question (a)). Low value for BSD; details below.
7. **Anticyclotomic twisting** (question (b)). Low value for `E/ℚ`. It is a template for Bertolini–Darmon theta
   elements; details below.
8. **Seesaw, exchange and norms** (question (c)). No rank-one formula; details below.
9. **Crystalline lifting and most Frobenii** (question (d)). Low; details below.

### (a) "Hecke `L`-values as squared norms" against Gross, Waldspurger and `GrossDefiniteFormula`

- **What it is.**
  - For an anticyclotomic `ν` and an integer `z ≥ 2`, `‖Θ(ν)‖² = A·L^S(z, ν⁻¹)`. Here `Θ(ν)` is the lift from `U(1)`
    to the definite `U(2z)`; this is Rallis's formula for `U(1) × U(2z)`, after Shimura, Yang, Harris–Li–Skinner and
    Finis.
  - At `z = 1`, a determinant theta period on `U(2)` gives the value.
  - **The constant `A` is only shown to exist and to be nonzero** (`exists_ne_zero_algPart_eq_mul_L`). The proof
    uses only the ratios `|L(z, (νϑ)⁻¹)/L(z, ν⁻¹)|`.
- **Against Gross and Waldspurger.**
  - Gross's formula is a `GL₂ × GL₁` toric period, `L(f,1)·L(f⊗χ_D,1) = c·⟨f,f⟩·m_D²`, with exact `c`. The corpus
    proves it at 11 and 37 (`gross_definite_formula_11`, `gross_definite_formula_37b`), with uniform inputs at every
    level. Kohnen–Zagier (`ShimuraKohnen/KohnenZagierAllD`) is the Shimura–Waldspurger form.
  - The readable edition has no `GL₂` form. Its values are `GL₁` values of characters of infinity type `(c, −c)`.
  - A CM elliptic curve's `ψ` is not anticyclotomic: `ψψ^c = N`. The nearest values are those of `ψ/ψ^c`, that is
    of `Sym² E`, not `L(E, 1)`.
- **Valuations.** `heightLe_inv_ratio` bounds `ℓ`-adic valuations of ratios of twisted to untwisted values from
  above, by Selmer lengths through Ribet's method. That is the `ord_ℓ L^alg ≤ length Sel` direction: the lower bound
  for `Ш`, not Kolyvagin's upper bound.
  - It does not bound `Ш(E)`.
  - It does not relate to Tamagawa factors. The "local loss" terms play their role for these characters, but no
    comparison is made.
- **Verdict.** It does not advance BSD directly. The integrality statement (`isIntegralMeasure_integralAlgebraicPart`,
  an integral group-ring element for all twists) is the shape of a Bertolini–Darmon theta element; see (b).

### (b) Anticyclotomic twists with small Selmer groups, against Kolyvagin, Bertolini–Darmon and `GaloisSelmer/`

- **Statement.** `exists_anticyclotomic_twist` gives one `ψ` of `ℓ`-power order, ramified at new primes `Q`. For
  `j ≤ m`, each Selmer datum has `len Sel_Q(Tψ^j) ≤ β_T + ε`, and each Stickelberger system has
  `v(ψ^j(Θ_Q)) ≤ β + ε`. The prime `ℓ` is arbitrary.
- **Its hypotheses exclude `E[ℓ^∞]` of a semistable curve** (`SelmerDatum`).
  - The base field `E` is CM.
  - `T/ϖ` is absolutely irreducible.
  - Some inertial `γ_*` at a place prime to `ℓ` acts by a scalar `ζ` with `ζ² − 1` a unit. On a curve with
    multiplicative or additive reduction, inertia is unipotent or acts by `±1` up to order 6, never by such a scalar
    on both lines. So it applies to twists `E ⊗ η` by characters of order `≥ 3`, never to `E` itself.
- **It bounds Selmer groups of twists, not `Sel(E/ℚ)`.** It is Mazur–Rubin's mechanism: "Diophantine stability", and
  Ranks of twists.
- **For BSD.** The relevant pieces are two templates:
  - `Selmer/Descent` (`exists_isTiedPrimes_card_le_and_length_le`), a Chebotarev descent of Selmer lengths;
  - `ClassSums` and `StickelbergerSystems`: integral elements `Θ_Q` with norm relations, Bertolini–Darmon's theta
    elements in `GL₁` form.

  With the corpus's Gross points at prime level, a `GL₂` theta element `θ_Q = Σ χ(σ)·φ_E(σ·x_Q)` would come from Gross
  points over ring class fields. Then `exists_anticyclotomic_twist` (abstract in its systems) would give an `χ` with
  `v_ℓ(L(E/K, χ, 1))` small: Vatsal-type nonvanishing mod `ℓ`. That serves Bertolini–Darmon's route to
  `Sel(E/K)` in rank 0 (a rank-0 alternative to Heegner points), but that route needs Shimura curves and level
  raising, which nothing here supplies.
- **Our `GaloisSelmer/`** is rank-2 Ribet with Eisenstein congruences. The overlap is in Ribet's method (§2 item 4),
  not in twisting.

### (c) Seesaw, exchange and norms of theta lifts, against Siegel–Weil, Kudla, and our Rallis and Siegel work

- **What they are.**
  - `D.seesaw_identity`: an iterated seesaw of definite unitary chains against Poincaré series. It does not show
    that its right side is nonzero.
  - `Exchange.exchange_identity`: Siegel–Weil-type, in the convergent range. `|c|²` is known only up to an
    uncomputed factor; the square's `κ` is not computed and not shown nonzero.
  - `AdjointThetaLift`: Rallis's formula and injectivity.
  - `Lib/SiegelWeil/Formula/WeilRange.siegel_weil`: coherent Siegel–Weil for `rk T > 2 rk S`.
- **None is a derivative.** There is no incoherent Eisenstein series, no `E′(0)`, no holomorphic projection and no
  height.
  - Gross–Zagier, and Kudla's arithmetic Siegel–Weil (VOLUMES V9), need the derivative at the centre, at the
    boundary of the convergent range, where regularisation is needed.
  - So (c) gives no rank-one formula and no Gross–Zagier piece.
- **Possible pattern value.**
  - `Lib/Adelic/AutomorphicForms/RealConvolution.exists_form_eq_tsum` ("a bounded Poincaré series, projected term by
    term, is a form") and `DiscreteSeries/CuspKernel` mirror T001's Poincaré series. They are for integrable discrete
    series of `U(p, q)`, which is weight `k ≥ 3` for `U(1,1)`. Weight 2 is the non-integrable case that T001's stretch
    needs Hecke's trick for.
  - `siegel_weil_one_vector` and `classSum_eq_mul_normDensity` match VOLUMES identity 2, but only for hermitian rank
    `≥ 3`, that is quadratic forms in `≥ 6` variables. Our cases, Eichler's quaternary forms and Gauss's ternary form,
    lie outside them.

### (d) Lifting crystalline classes, attached Galois representations, most Frobenii

- **`New/Congruences/Lifting/*`.** It bounds crystalline cup-product defects for large Hodge–Tate weights over
  unramified `ℚ_p`, `p ≥ 5`, by Kisin modules. Elliptic curves have weights `{0, 1}`, where Fontaine–Laffaille
  suffices; the corpus has it (`FontaineLaffaille/`, 1.144, 1.148, 1.179).
  - Not needed for BSD at good `p`.
  - At `p ∣ N` the corpus uses the Tate curve (`LocalTamagawa/`, 1.289).
- **Attached representations** (`Lib/GaloisRep/Main/*`). They are for definite unitary eigenforms and are not needed
  for curves.
- **"Most Frobenii"** is ported and useful as a comparison tool (§2 item 3).
- **`Lib/PadicHodge/BlochKato`** (`crysCocycles.finrank_eq`) could state `H¹_f` local conditions in Bloch–Kato's
  language if `p`-adic Selmer groups ever replace `p`-torsion ones; not on the current road.

### (e) What TauCeti has already ported, usable without a pin change (pin `0ebf08ec`)

The corpus uses none of these yet: a `git grep` of `tau-track/TauTrack` for `cocycleSelmerModule`, `ribetCocycles`,
`mostFrobenii`, `exists_ribet_polynomial`, `FittingIdeal` and `TauCeti.RingTheory.DiscreteValuationRing` found 0
files.

| TauCeti file | Main declarations | Source in the readable edition | BSD use |
|---|---|---|---|
| `RepresentationTheory/Homological/GroupCohomology/Cocycle/SelmerModule` | `TauCeti.cocycleSelmerModule`, `comp_mem_cocycleSelmerModule_iff`, `cocycleSelmerModuleMap` | `Lib/GaloisRep/Main/{SelmerModules,DivisibleSelmerModules}` | `Sel` with `O/a` versus `K/O` coefficients |
| `RepresentationTheory/Homological/{GroupCohomology,ContCohomology}/Sah` | `IsCocycle₁.isCoboundary₁_of_commute`, `ContCohomology.res_injective_of_smul_eq` | `New/Congruences/Selmer/SelmerData` | K1 step C5, generic |
| `RepresentationTheory/Homological/GroupCohomology/Cocycle/Ribet`, `GroupAlgebra/RibetElement`, `LinearAlgebra/Matrix/Charpoly/{Ribet,Amitsur}` | `TauCeti.ribetCocycles`, `exists_submodule_injOn_fst_of_mem_ribetCocycles`, `TauCeti.exists_ribet_element_of_tied_rows(_of_blocks)`, `AlgHom.exists_ribet_polynomial` | `New/Congruences/FirstOrder/RibetMethod`, `LocalLoss/Basic` | Ribet's method |
| `RingTheory/TraceFunctional/*`, `RepresentationTheory/Character/TraceIdentities`, `Semisimple/*` | `LinearMap.exists_algHom_trace_eq_of_trace_identities` | `Lib/GaloisRep/Pseudocharacter/*` | Pseudocharacters |
| `NumberTheory/NumberField/AbsoluteGaloisGroup/MostFrobenii/{Basic,Density,Charpoly}` | `mostFrobenii`, `mostFrobeniiAt`, `instNeBotMostFrobeniiAt`, `charpoly_eq_of_mostFrobeniiAt_approx` | `Lib/GaloisRep/Main/{Defs,AttachedRepresentations}` | Trace comparison |
| `RepresentationTheory/Homological/GroupCohomology/TameRelation` | `IsCocycle₁.smul_apply_eq_smul_apply_of_conj_eq_pow` | `New/Congruences/Selmer/Untied` | Tame-inertia relation at Kolyvagin-type primes |
| `NumberTheory/NumberField/RestrictedRamification/UniformVanishing` | `exists_openNormalSubgroup_forall_mem_Z1` | `New/Congruences/Selmer/OneSystem` | Cocycles mod `m` of `G_{K,S}` on one finite quotient |
| `RingTheory/DiscreteValuationRing/{Length,KernelLength,MatlisDual}`, `RingTheory/FittingIdeal/{Length,TriangleCost}` | `isLeast_length_ker`, `length_ker_eq_addVal_det`, `length_orthogonalBilin`, `exists_mem_minorsIdeal_addVal_eq_length` | `Lib/General/Algebra/{SharpMinors,FittingIdealsAndLengths}`, `FirstOrder/FittingBlock` | Group structure of finite Selmer and `Ш` modules |
| `GroupTheory/SpecificGroups/Cyclic/DiscreteLog`, `NumberTheory/Padics/PrimitiveRootModEq` | `ZMod.exists_monoidHom_units_eq_ofAdd_one`, `Nat.Coprime.exists_modEq_one_forall_isUnit_pow_sub_one` | `Lib/Cyclotomic/Kolyvagin/*` | Small lemmas for Kolyvagin primes |
| `NumberTheory/NumberField/Quadratic/ChowlaSelberg`, `ModularForms/DedekindEta/LimitFormula`, `Analysis/SpecialFunctions/Elliptic/CMLattice` | `chowlaSelberg_classMean`, `logPeriod`, `epsteinZeta` | `Lib/CM/{ChowlaSelberg,KroneckerLimit,FiniteLattices}` | Periods at CM points; the corpus has `S73/ChowlaSelbergHeegner` |
| `NumberTheory/NumberField/CMField/UnitaryGroup/*` (43 files) | `FramedHermitianSpace.algebraicModularForms(OfLevel)`, `IsNeighborVector`, `normOneVectors` | `Lib/Adelic/*`, `Lib/SiegelWeil/Mass` | Unitary analogue of our Brandt modules; not on the BSD road |
| `NumberTheory/ThetaLift/*` (38), `LFunctions/Zeros/OneSidedBound/*` (92) | Parameter budgets, the root lemma, `LFunction_ne_zero_of_primeRemainder_le` | the RH chain | None for BSD; for RH-ROUTE option B |

---

## 3. Statements worth porting or rebuilding as our own constructions (with attribution)

Sizes are rough line counts for an own construction in the corpus.

| Readable-edition path and declaration | What it would give the BSD road | Size |
|---|---|---|
| `Lib/Cyclotomic/Kolyvagin/DerivativeCocycles`: `New.OddPart.IsKolyvaginSystem`, `exists_isKolyvaginSystem`, `derivativeSum` (1,034 lines) | The shape of a depth-`n` Kolyvagin system: `κ_S` for every `S ⊆ P`, `O/pⁿ` coefficients, and the Frobenius-to-inertia relation as a structure field. Rebuild it for `H¹(K, E[pⁿ])` as an extension of `Kolyvagin/HeegnerSystem`. | 1,500–3,000 |
| `Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds`: `exists_detecting_points_component`, `reciprocity_mod_ell`, `artin_reciprocity_of_mem_component` (1,168 lines) | The inductive length bound: `Sel_{p^∞}` is detected by `v_p(index) + 1` elements. With item 1, this is Kolyvagin's `#Ш(E/K)[p^∞] ∣ [E(K) : ℤy_K]²`: "Kolyvagin at every `p`" where `p` divides the Heegner index. | 2,000–4,000 |
| `Lib/Cyclotomic/OddSha`: `New.exists_length_shaOdd_le` | A model statement: one explicit integer bounds a length at every prime at once. It is the template for a uniform-in-`p` `Ш` bound in T018's general theorem. | Reference only |
| `New/Congruences/Selmer/ClassSums`: `exists_isTwistMeasure`; `Selmer/StickelbergerSystems`: `StickelbergerSystem` | The interface "integral group-ring elements with norm relations". Instantiated with Gross points over ring class fields, it gives Bertolini–Darmon theta elements in `GL₂`. | 800–1,500 for the interface |
| `New/Congruences/Selmer/GeneralTheorem`: `exists_anticyclotomic_twist` (abstract in its systems) | Applied to such theta elements: an anticyclotomic `χ` with `L(E/K, χ, 1)` of small `ℓ`-adic valuation. The Selmer half needs the scalar-inertia hypothesis, which `E` fails. | 1,500+ (with `RootsOfUnity`, `OneSystem`); low priority |
| `New/Congruences/Selmer/Descent`: `exists_isTiedPrimes_card_le_and_length_le`, `SelmerDatum.length_tiedSelmer_pow_le` | A Chebotarev descent on Selmer lengths with reciprocity in place of Poitou–Tate. Our K1 Theorem B uses the same principle; this is the `pⁿ` version. | 1,000–2,000 |
| `Lib/ClassField/GreenbergWiles/CocycleCounts`: `card_trivialised_of_isHigmanProjective`, `hasFewCocycles_of_central` | A Greenberg–Wiles-type count without local duality, for Selmer orders when Kolyvagin does not apply (for instance `p` an isogeny prime). | 800–1,500 |
| `Lib/CM/ChowlaSelberg`: `New.CMLattice.complex_multiplication_theta` | A step towards Shimura reciprocity for H2 (Galois action on CM points over ring class fields). It does not identify the adele with the Artin map, so it is not enough alone. | 500–1,000 to extend |
| `Lib/SiegelWeil/OneVector/SiegelClassSum`: `classSum_eq_mul_normDensity`; `Lib/SiegelWeil/Mass`: `classSum_card_norm_one_eq_mass` | A pattern for VOLUMES V1 and V4 (mass formula, Siegel–Weil for one vector). They would need restating for quadratic forms in 3 and 4 variables, outside Weil's range. | Pattern only |

For the T001 and T002 analytic half of Gross–Zagier, and for composite level and additive reduction, nothing in the
readable edition is worth porting.

---

## 4. What could not be determined

- **Proof-level checks.** Whether `exists_detecting_points_component` (cyclotomic) transfers to the Heegner setting
  without new ideas at `p` dividing the index. Rubin's adaptation went the other way, from Heegner points to Gauss
  sums. The proofs were not read.
- **The constant of `CharacterLiftNorm`.** Its head says the squared norm is "an explicit multiple" of the `L`-value,
  while `TwistedRatio` exports only `∃ A ≠ 0`. Whether the explicit constant is stated anywhere (in
  `inner_trivialLift_self_eq_L`) was not checked line by line.
- **TauCeti upstream after our pin.** TauCeti upstream after `0ebf08ec` was not inspected. `RH-ROUTE.md` notes daily
  commits; more of `New/Congruences` or `Lib/Cyclotomic/Kolyvagin` may have landed since 1 Dec.
- **Octo coverage.** Octo has no `local.db` for the corpus and no TauCeti corpus, so it searched Mathlib, core and
  Batteries only. For TauCeti and the corpus, grep was the search (§5).
- **The compact edition** (`grh-compact/`) was not read. Its `Lib/Cyclotomic/Kolyvagin/{Components,ComponentBound}`
  may state the length bound in a shorter form.

## 5. Searches behind each "has" and "lacks" (16 Dec 2026)

- **Readable edition** (GitHub code search, `repo:lsernau/grh-lean path:grh/src`):
  - 0 hits each: "holomorphic projection", Brandt, "incoherent", Gelbart, Jacquet–Langlands;
  - Heegner and `WeierstrassCurve`: 0 (whole repo);
  - quaternion: 4 files, all incidental;
  - Bertolini: 1 file (`ClassSums`);
  - Kolyvagin: `Lib/Cyclotomic/*` only;
  - Eichler: Eichler–Shimura and Witt only.
- **Corpus** (`git grep -l -i` over `tau-track/TauTrack`, deep-run worktree at `1da0213`):

  | Term | Files |
  |---|---|
  | `Siegel.Weil` | 2 |
  | Rallis | 0 |
  | seesaw | 0 |
  | Kudla | 6 (Zeta12, S51) |
  | Waldspurger | 22 |
  | theta lift | 24 |
  | unitary group | 2 |
  | hermitian | 42 (lattices) |
  | algebraic modular form | 0 |
  | Weil representation | 24 |
  | Fock | 2 |
  | Hecke character | 39 |
  | anticyclotomic | 0 |
  | Ribet | 36 |
  | pseudocharacter | 0 |
  | Cassels | 20 |

  - Kolyvagin depth: "depth-two" in `KolyvaginArgument.lean:32`; no `ZMod (p ^ n)` in `Kolyvagin/`.
- **TauCeti at `0ebf08ec`** (`grep -rl -i` over `TauCeti/`):

  | Term | Files |
  |---|---|
  | Rallis | 15 |
  | seesaw | 4 |
  | Waldspurger | 6 (incidental) |
  | Weil representation | 30 |
  | Fock | 79 |
  | pseudocharacter | 45 |
  | Ribet | 24 |
  | Kolyvagin | 16 |
  | Chebotarev | 113 |
  | Poitou | 6 |
  | `SelmerStructure` | 16 |
  | Greenberg–Wiles | 3 |
  | Bloch–Kato | 2 |
  | crystalline | 40 |
  | Gross–Zagier | 4 |
  | Heegner | 14 |
  | Shimura reciprocity / main theorem of CM | 1 |
  | anticyclotomic | 1 |
  | `mostFrobenii` | 3 |
  | Brandt | 0 |
  | algebraic modular form | 25 |

  - Files citing `grh-lean`: 868, mapped in `tauceti_grh_map.txt`.
- **Octo** (`--scope everything`: Mathlib, core, Batteries). Nearest hits had distance ≥ 0.80 and were unrelated for:
  - "Rallis inner product formula";
  - "Siegel–Weil formula";
  - "Kolyvagin derivative … Euler system";
  - "holomorphic projection";
  - "Ribet's lemma";
  - "pseudocharacter".
