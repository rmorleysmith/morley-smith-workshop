# Routes to discharging RH in the corpus (16 Dec 2026)

The corpus takes the Riemann hypothesis, and GRH for Dirichlet and Hecke characters, as named hypotheses. This note
lists where they enter, the routes now public, and how the steps of the readable route match the corpus. The matches
in §3 come from reading the guide of that route, not from its proofs, and each is to be checked before use.

## 1. Where the hypotheses enter

All in `tau-track/TauTrack/S75/`, the explicit-formula tower (see also `docs/CS-RH-GRH-EQUIVALENCES.md`).
- **`(hRH : RiemannHypothesis)`, 9 theorems**, in `RieszWeil`, `ExplicitFormula`, `ArchCompare` and
  `AnalyticCorollaries`. They give Weil positivity and the positivity of derivatives of the completed `ζ`.
- **`DirichletGRH`, 3 theorems**, in `RieszWeilDirichlet` and `ArchCompareDirichlet`.
- **`HeckeGRH`, 5 theorems**, in `HeckeClassExplicit`, `HeckeClassZeros`, `HeckeRayXi` and `RayExplicit`.

## 2. Public routes

1. **Alpöge's theta-lift chain** (with Claude, 20 Nov 2026; `leanprover-community/riemann-hypothesis`, no licence).
   - **The readable edition.** `lsernau/grh-lean`, Apache 2.0, was produced with colleagues at Anthropic and Claude.
     It has a readable edition of about 300,000 lines and a compact one of about 76,000. It proves RH and GRH for
     Dirichlet `L`-functions on the standard axioms. It has passed machine checks only, and no paper accompanies it.
   - **The TauCeti port.** TauCeti is porting the readable edition into its library, with attribution in each file.
     - Our pin (`main-2026-12-01`) has 92 modules in `NumberTheory/LFunctions/Zeros/OneSidedBound/` and 38 in
       `NumberTheory/ThetaLift/`.
     - Upstream commits continue daily (16 Dec: "twisted lattice of a family of lifts for admissible data").
     - The final theorem has not landed. Upstream has only the reformulations of `RiemannHypothesis` (zero-free
       half-plane, strip form).
2. **OpenAI's ERH** (`openai/math` family 384, 11 Dec 2026, unrefereed).
   - **Claims.** ERH for every Dedekind zeta function, and with it GRH for finite-order Hecke characters, with Lean
     comparator statements.
   - **Method.** The model is the Stepanov–Bombieri proof of RH for curves over finite fields, with a tensor in place
     of the determinant (`docs/VOLUMES-PACKAGE.md`, V11).
3. **The function-field model.** Stepanov's method, as simplified by Bombieri (Séminaire Bourbaki 430, 1973). TauCeti
   has its interpolation and auxiliary-polynomial steps in `FieldTheory/Finite/Stepanov/`.

Routes 1 and 2 both reduce to a one-sided bound for a sum over primes, and the zero-free half-plane follows. Route 1
reaches the bound with a theta chain, route 2 with a tensor.

## 3. The steps of the readable route against the corpus

The readable edition's `GUIDE.md` names the steps below. The parameters are a CM field `E = K(ζ)` with
`K = ℚ(√−d)`, `d ≡ 7 (mod 8)`, and definite hermitian spaces over `E` of rank about `x⁵`, joined by a chain of about
`√x` theta lifts. The argument is asymptotic in `x`.

| Step of the readable route (guide's words) | Corpus pieces to compare |
|---|---|
| Algebraic modular forms on definite unitary groups; theta kernels between definite spaces | The Brandt module (1.312) is the definite case for a quaternion algebra; Gross's algebraic modular forms (`VOLUMES-PACKAGE` V8); `EvenQuatGram.thetaForm` |
| Hecke `L`-values as squared norms of theta lifts | Gross's formula, `L(f,1)·L(f⊗χ_D,1) ∝ ⟨φ_E, c_D⟩²` (`GrossZagier/GrossDefiniteFormula`; at every prime level, agent running) |
| The seesaw identity; Poincaré series; a Petersson second moment | Siegel–Weil and Kudla's seesaw (S65, `Hub/`); `GrossZagier/RankinSelbergOne` |
| Twisted lattices, index and covolume | Masses, discriminants and Smith forms (`VOLUMES-PACKAGE` §1, §6) |
| Heights and the product formula | Arithmetic tensor geometry's product formula for tensors (V11) |
| Congruences, Selmer groups, Galois representations | `GaloisSelmer/`; Kolyvagin in the BSD ladder |
| Derivatives of theta functions (jets) that count primes | The Serre derivative and `ϑ′(0) = −2πη³` (E₈/Siegel base); the Bell derivations `D_{v_p}` (DICTIONARY §14) |

## 4. Options

- **A, the map. Done 16 Dec 2026, with BSD as the lens: `docs/THETA-CHAIN-BSD-MAP.md`.** The readable edition has
  nothing on elliptic curves, Heegner points or derivatives. For BSD it offers:
  - a depth-`n` Kolyvagin system template (cyclotomic, after Rubin);
  - Chebotarev descent on Selmer lengths;
  - Greenberg–Wiles-type cocycle counts;
  - the following, already in TauCeti at our pin: lengths and Fitting ideals of finite modules (`KernelLength`,
    `MatlisDual`, `FittingIdeal/Length`, `cocycleSelmerModule`), "most Frobenii", Ribet polynomials and Sah's
    lemma.

  The original option text follows.
- **A, the map (original option).** Read the readable edition step by step against the corpus. For each step, record whether the
  corpus has the step, a special case of it (for example rank one, or a quaternion algebra in place of a hermitian
  space), or nothing. This is reading only. It tells us how much of route 1 is already ours, and which pieces are
  worth building as our own constructions, with attribution to Alpöge and the edition's authors.
- **B, the import.** When TauCeti's port reaches `RiemannHypothesis` and Dirichlet GRH, bump the pin
  (`tauceti-pin-bumps-allowed`) and discharge the 12 hypotheses of §1 that these cover. `HeckeGRH` beyond `ℚ` would
  stay a hypothesis: route 1 covers Dirichlet characters only.
- **C, the model case.** The Hasse bound for elliptic curves over `𝔽_p` is already in TauCeti
  (`WeierstrassCurve.hasse_bound`, `AlgebraicGeometry/EllipticCurve/HasseBound.lean`, proved through the Weil
  pairing). Stepanov's steps are separately in `FieldTheory/Finite/Stepanov/`. Combined with the Brandt eigenlines of
  1.312, the bound gives `|a_ℓ| ≤ 2√ℓ` on each rational eigenline at the generated levels. This is the Ramanujan
  bound on those lines, the spectral gap of §6 of the volumes package. It is a small step of our own; proving Hasse
  again by Stepanov's method would be a reproduction.
