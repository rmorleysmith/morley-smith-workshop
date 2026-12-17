# Strong BSD for `E₉₉`, round two: Kolyvagin's inputs over `ℚ(√−2)`

Formalised 17 Dec 2026 on branch `lane/bsd99-2`, continuing `docs/CORNERS-BSD99.md` (round one,
STRUCTURES 1.338). The Lean files are in `tau-track/TauTrack/Corners/BSD99/` (namespace
`TauTrack.Corners.BSD99`). The exact checks are in `scripts/numerics/corners/bsd99/bsd99_heegner.py`.

**Status.**
- No `sorry`, `axiom` or `native_decide`. `decide +kernel` is used only on finite checks: point
  counts over `ZMod 2`, `ZMod 3`, `ZMod 5`, `ZMod 7`, `ZMod 11`, and a square sieve on 68 integers.
- Every theorem named in bold below prints `[propext, Classical.choice, Quot.sound]` under
  `#print axioms`.
- Each new module builds from a clean state of its own outputs in 10–14 s under the 6 GB cap. The
  cgroup `memory.peak` of the capped scope is at most 1.07 GB; `/usr/bin/time -v` reports a maximum
  resident set of 5.85 GB for `Kolyvagin99`, which counts the shared mapped `.olean` files.

**Result in one line.** `LocalTamagawa.kolyvagin_over_rat_of_sign_neg_one_of_vanishing` has four
inputs. For `E₉₉` over `K = ℚ(√−2)` and `p ∉ {2, 3, 5, 11}`, three are proved here: the local
condition at every place, the surjectivity of `ρ̄_{E₉₉,p}` and (h5) for the explicit point
`y_K = (−1/2, 3/2 + 7√−2/4)`. The fourth, a system of Heegner points over the ring class fields,
is not constructed. `kolyvagin_E99_of_heegnerPoints` states the reduction. **Strong BSD for `E₉₉` is
not proved.** `Ш(E₉₉)[p] = 0` is not proved for any odd `p`.

## 1. Results by module

### `RhoBar99.lean`: `ρ̄_{E₉₉,p}` is surjective for `p ≠ 2, 5`
- `exists_smul_eq_of_twist`: **a quadratic twist of a surjective representation is surjective.** The
  hypothesis is an automorphism `R` of the module with `R² = −1`. If `σ₁` realises `Φ⁻¹AΦ` and
  `χ(σ₁) = −1`, then `σ₁γ²` realises `A`, where `γ` realises `R`.
- `smul_E99_eq_curve11a3`, `twistPointEquiv`, `twistPointEquiv_map`: over `ℚˢ` with `α² = −3`,
  `(x, y) ↦ (α²x, α³y + (3 − 3α)/2)` is an isomorphism `11a3 ≅ E₉₉`, and it satisfies
  `Ψ(σP) = χ₋₃(σ)·σΨ(P)`.
- `rhoBarSurjective_curve11a3`, from the corpus's large-image theorem (`c₄ = 16`, `a₂ = −2`).
- **`rhoBarSurjective_E99`: `RhoBarSurjective E₉₉ p` for every prime `p ≠ 2, 5`.**
- Source: Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques* (1972),
  §5.4.

### `LocalConditions99.lean`: the local condition at every place, `p ∉ {2, 3, 11}`
- **`tamagawaNumberAt_E99_place3`, `tamagawaNumberAt_E99_place11`: `c₃ = c₁₁ = 1`** at the places of
  `𝓞 ℚ`, by Tate's algorithm. Round one's versions live on `HeightOneSpectrum ℤ`.
  - At 3 the type is `I₀*`, and the residue cubic `T³ + T² − 1` has no root in `𝔽₃`.
  - At 11 the type is `I₁`.
- `card_point_curve99_zmod_three`, `card_point_curve99_zmod_eleven`: the nonsingular points of the
  reductions number `3` (a cusp) and `12 = 11 + 1` (a nonsplit node, `a₁₁(E₉₉) = −1`).
- **`eq_zero_of_nsmul_eq_zero_E99_place3`: `E₉₉(ℚ₃)[p] = 0` for `p ≠ 3`.**
- **`eq_zero_of_nsmul_eq_zero_E99_place11`: `E₉₉(ℚ₁₁)[p] = 0` for `p ∤ 2·3·11`.**
  - Both come from `Kolyvagin.LocalTorsion.eq_zero_of_nsmul_eq_zero_of_coprime`. Torsion prime to
    the residue characteristic injects into `E_ns(𝔽_ℓ)` once `[E : E₀]` is prime to it.
- **`descentClassesVanishAt_E99`: `DescentClassesVanishAt E₉₉ p w` for every finite place `w` of a
  quadratic Galois field in which 3 and 11 split, and every prime `p ≠ 2, 3, 11`.**
  - Places of good reduction are handled by `hasGoodReduction_over_K_of_not_dvd`.
  - Places above 3 and 11 are handled through `K_w ≅ ℚ_ℓ` (`adicCompletionEquiv_of_jacobiSym_eq_one`).
- Source: Silverman, *The Arithmetic of Elliptic Curves*, VII.3.1 and VII.6; Tate (1975).

### `MinusPart99.lean`: `(−1, 7)` on the twist by `−8` is divisible by no `n ≥ 3`
`E^{(−8)} : y² = x³ − 12x + 38` (`curveT`, conductor 6336) is the twist of `E₉₉` by `ℚ(√−2)`.
- **`torsion_curveT_eq_bot`**: `E^{(−8)}(ℚ)` is torsion-free (`#E(𝔽₅) = 5`, `#E(𝔽₇) = 6`).
- **`dupBounds_curveT`**: the duplication bounds of `Index11.HeightBound` hold with `ε = 42768`,
  `n = 3`, `K = 473`. The Bézout cofactors and the three nonnegative forms are in the script.
- **`pow_le_of_nsmul_eq_of_integral`**: a variant of `DupBounds.pow_le_of_nsmul_eq` for an integral
  `T` (there `2T` had to be integral). From `n • R = T` it gives
  `max(|x(R)|, 1)²⁷ ≤ max(|x(T)|, 1)³ · K · (n₀ε)⁹`.
- `eq_neg_one_of_nonsingular`: the only integral point with `|x| ≤ 63` has `x = −1`. The kernel sieve
  of `Index11.IntegralPoints` checks this on `[−4, 63]`; below `−4` the cubic is negative.
- **`nsmul_ne_pointT`: `n • R ≠ (−1, 7)` for every `n ≥ 3` and `R ∈ E^{(−8)}(ℚ)`.**
  - A divisor `R` is integral (`Index11.IntegralDescent`), so `|x(R)| ≤ 63`, since
    `63²⁷ ≤ 473 · 128304⁹ < 64²⁷`.
  - Then `R = ±T`, and `(n ∓ 1)T = 0` contradicts torsion-freeness.
- Source: Silverman, *The Arithmetic of Elliptic Curves*, VIII.9 (height bounds); the method is that
  of `Index11.AllPrimes`.

### `HeegnerPoint99.lean`: `y_K` and (h5)
- `heegnerPoint99`: **`y_K = (−1/2, 3/2 + 7s/4) ∈ E₉₉(K)`**, where `s² = −2`.
- `psi99`, `psi99_some`, `map_psi99`: the twist map `ψ : E₉₉(K) ≃+ E^{(−8)}(K)`,
  `(x, y) ↦ (−2x − 2, −2sy + 3s)`, from the change of variables `(s, −2, 0, 3s)`. It satisfies
  `σψ(P) = −ψ(σP)` when `σs = −s`.
- **`psi99_heegnerPoint99`: `ψ(y_K) = (−1, 7)`**; `map_heegnerPoint99`: `σy_K = −y_K`.
- **`heegnerPoint99_ne_nsmul_add`: `y_K ∉ nE₉₉(K) + E₉₉(K)_tors` for every odd `n ≥ 3`.**
  - Suppose `n • Q + T₀ = y_K`. Apply `ψ(· − σ·)`; both terms descend to `E^{(−8)}(ℚ)`, so
    `2(−1, 7) = nR′`.
  - Since `n` is odd, `(−1, 7) ∈ nE^{(−8)}(ℚ)`, which `nsmul_ne_pointT` excludes.
- **`heegnerPoint99_not_mem_nsmul`: (h5) at every odd prime `p`.**
- The identification of `y_K` as a Heegner point is numerical (§3).

### `TwistedDescent99.lean`: the Galois step of the twisted construction
The setting is a group `G` and two modules intertwined by `Ψ` up to a character `χ : G → {±1}`.
- **`smul_twist_sub`**: if `σ` fixes `P` and `Q` when `χ(σ) = 1` and swaps them when
  `χ(σ) = −1`, then `σ` fixes `Ψ(P − Q)`. `smul_twist_add` is the analogue for sums.
- **`sum_smul_twist`**: `Ψ` commutes with traces over elements of trivial character.
- **`smul_twistPointCoeffEquiv_sub`, `sum_smul_twistPointCoeffEquiv`**: the instance
  `Ψ : 11a3 → E₉₉` over `ℚ̄`, with `χ(σ)` read off from `σ√−3 = ±√−3`.

### `Kolyvagin99.lean`: the reduction
- **`kolyvagin_E99_of_heegnerPoints`**: let `p ∉ {2, 3, 5, 11}`, and let `pts` be any
  `RingClassHeegnerPoints finrank_Kneg2 _ σ₀ E₉₉ p B₁ hgood (−1) y_K`. Then `rank E₉₉(ℚ) = 0` and
  `Ш(E₉₉/ℚ)[p] = 0`.
- The proof is the corpus's Kolyvagin theorem. It is fed `descentClassesVanishAt_E99`,
  `rhoBarSurjective_E99` and `heegnerPoint99_not_mem_nsmul`; that it typechecks confirms the three
  inputs have the right form.
- `pts` is an argument, not an assumption about `E₉₉`: nothing here produces one.

## 2. The Heegner system: what stops, and the exact missing lemmas

**The construction the numerics support (target 1).** Let `f = f_s` be a Kolyvagin conductor.
Kolyvagin primes are inert and at least 13, so `3 ∤ f`. Let `x_{3f}` be the level-11 Heegner point
of conductor `3f`, and `g` the generator of `Gal(K[3f]/K[f])`, a group of order `2` because 3 splits
in `K`. The candidate is

  `y′_s = c_s · Ψ(φ̂(x_{3f}) − g φ̂(x_{3f}))`, with `c_s = ∏_{q ∈ s} χ₋₃(q)`,

where `φ̂ : 11a1 → 11a3` is the dual of the Vélu quotient `π : 11a3 → 11a1`
(`BSDLadder.Velu11`), so `φ̂ ∘ π = [5]`. The numerics of §3 identify `y_K` with `Ψ(P₁ − P₂)` for the
`X₁(11) = 11a3` points `P_a` at `τ + a/3`, and `π(P_a)` is the `X₀(11)` point there. So one
expects `y′_∅ = ±5 y_K`, which is not proved here. For `p ≠ 5`, (h5) for `±5 y_K` follows from
`heegnerPoint99_not_mem_nsmul`, because 5 is invertible modulo `p`.

`TwistedDescent99` proves the Galois step: `y′_s` is fixed by `Gal(K̄/K[f])`, given
`K[3f] = K[f](√−3)`. Traces pass through `Ψ`, and `a_q(E₉₉) = χ₋₃(q) a_q(11a1)` is
`Twists.Twist99.hcoeff_curve99`. What is missing, in order:

- **(M1) Public access to the level-11 Heegner points.**
  - `Heegner/Level11HeegnerSystem.lean` builds the system for 11a1 only through
    `mkRingClassHeegnerPoints`, at the conductors `kolyvaginConductor s`.
  - The lemmas the twisted construction needs at conductor `3f` are `private`: `yHeegner`,
    `yHeegner_spec`, `artin_smul_yHeegner`, `sum_pow_smul_yHeegner`, `trace_yAtLevel`, the
    `frob_cong` and `conj` lemmas, and `natCard_ker_mapPic_mul`.
  - The lane brief forbids editing existing files. A public restatement of those lemmas (an edit to
    that file, or a copy of about 4,000 lines) is the first missing piece.
- **(M2) Conductor 3.** `yHeegner` takes `13 ≤ f` (`hf13`), through
  `one_lt_natCard_pic_of_ge_thirteen`, to know that `j(O_f) ∉ ℚ`. At `f = 3` one has
  `#Pic(O₃) = h(−72) = 2`, so the conclusion holds, but no lemma states it. The base point
  `y′_∅ = c Ψ(φ̂(x₃) − g φ̂(x₃))` needs it.
- **(M3) `K[3] = K(√−3)` and `K[3f] = K[f](√−3)` for `3 ∤ f`.** This is genus theory for
  discriminant `−72 = (−3)·24`.
  - The degree is available: `[K[3f] : K[f]] = 2` from `finrank_ringClassFieldOf_mul`.
  - Missing: `√−3 ∈ ringClassFieldOf K 3`. Routes are the main theorem of CM
    (`Heegner.MainTheoremCM.adjoin_jSep_eq_ringClassFieldOf`) with an explicit
    `j(O₃) ∈ ℚ(√6)`, or the norm-group description of `ringClassField`.
  - Missing: `√−3 ∉ ringClassFieldOf K f`, from `isUnramifiedAt_ringClassFieldOf` at the primes
    above 3 and the ramification of `K(√−3)/K` there.
- **(M4) The 5-isogeny `11a1 → 11a3` over `ℚ`**, with its Galois-equivariant map on points.
  `BSDLadder.Velu11` has the Vélu quotient in the other direction. A system on `X₁(11) = 11a3`
  directly would avoid this.
- **(M5) The congruence and conjugation relations for twisted points.**
  - `frob_cong`: at `λ | q` (`q ∤ 6`), reduction commutes with `Ψ`, and
    `Frob_λ ∘ Ψ = χ₋₃(q)·Ψ ∘ Frob_λ` on reductions.
  - `conj_y`: `τ₀` sends `√−3` to `−√−3`, so the sign of the twisted system is
    `−ε₁₁·χ₋₃(σ′)`. It must be checked to be `−1`, as `kolyvagin_over_rat_of_sign_neg_one_of_vanishing`
    requires.
  - Both reduce to the level-11 relations through `smul_twist_sub` once (M1) is available.

**The level-99 route.** A `PeriodBridge 99` with a direct Heegner pipeline does not apply.
`HeegnerDenom`, `HeegnerPrime`, `HeckeBaseOne` and `IsGamma0Fn` all take `[Fact N.Prime]`.
`GrossZagier.RankinSelbergOne.twistChiD` produces a `Γ₁(N·D²)` form, and no lemma shows the twist
is `Γ₀(99)`-invariant. Every corpus bridge is at prime level: 11, 37 (`Bridge37b/`, `HeegnerDenom/`,
`KolyvaginDeep/Bridge37a`), and `Level{N}/Bridge{N}.lean` for `N` = 67, 73, 89, 109, 113, 139,
179, 233, 353 (`ls TauTrack/Level*/Bridge*.lean`, 17 Dec 2026).

## 3. Numerics (`bsd99_heegner.py`, exact assertions)
- `y_K` lies on `E₉₉`, and `(s, −2, 0, 3s)` carries `E^{(−8)}` to `E₉₉` and `y_K` to `(−1, 7)`.
  Conjugation negates `y_K`.
- For `E^{(−8)}`: conductor 6336, root number `−1`, PARI `ellrank` bounds `[1, 1]` with point
  `(−1, 7)`, trivial torsion, `#E(𝔽₅) = 5` and `#E(𝔽₇) = 6`.
- All certificates of `MinusPart99`: the Bézout identities, the three forms and `Bmax = 63`. The only
  square value of the cubic on `[−4, 63]` is at `x = −1`, and the twenty sieve moduli certify every
  other `x`.
- **The analytic Heegner point.** Two computations are recognised as the same point
  `(1/2, −1/2 ± 7√−2/4)` on `[0, 0, 1, −3, −5]`, which is `∓y_K` on `E₉₉`:
  - `Σ aₙ(E₉₉) qⁿ/n` at `τ = (−116 + √−8)/198` (the form `[99, 116, 34]`);
  - the twisted level-11 sum `(φ₁₁(τ + 1/3) − φ₁₁(τ + 2/3))/√−3`.
  The script asserts the recognition (`bestappr`, `algdep`), not the floats.
- So `y_K` is, up to sign, the Heegner point, and its index in `E₉₉(K)⁻ ≅ E^{(−8)}(ℚ)` is `1`.

## 4. The primes Kolyvagin does not reach here
- **`p = 2`**: done in round one (`sha_torsionBy_two_E99`).
- **`p = 5`**: `ρ̄_{E₉₉,5}` is reducible. 11a3 has a rational 5-torsion point, so `E₉₉` has a rational
  5-isogeny with kernel `ℤ/5 ⊗ χ₋₃`, and `E₉₉(ℚ)[5] = 0`.
  - The corpus's odd-degree isogeny descent (1.293) needs a kernel generated by a rational point.
  - What is missing is exactly T013's (P1), an isogeny over `ℚ` for a Galois-stable kernel without
    rational points, and (P2), twisted Kummer theory. Here they are needed at `ℓ = 5`, `ψ = χ₋₃`.
  - `tasks/open/T013-twisted-odd-isogeny-descent.md` is written for `ℓ = 3`, `ψ = χ₋₈`; its
    stretch goal covers any odd `ℓ`. The template `HeegnerDenom/ShaThree37b.lean` has a rational
    kernel (Vélu's `37b3 → 37b1`).
- **`p = 3`**: the local condition fails at two places.
  - At `w ∣ 11` (nonsplit `I₁`): `3 ∣ #E_ns(𝔽₁₁) = 12`, so the torsion criterion fails. The corpus has
    only the split case (`descentClassesVanishAt_of_splitMultiplicative`).
    - Missing: the nonsplit analogue. With `c_w = 1`, `H¹(k_w, Φ_w) = 0`, and unramified classes
      vanish.
  - At `w ∣ 3` (`I₀*`, residue characteristic 3): missing a local condition at residue
    characteristic `p` for additive reduction.
- **`p = 11`**: at `w ∣ 11` the residue characteristic is `p` and the node is nonsplit.
  `DescentDatum.pointRes_classQ_eq_zero_of_unramified_splitNode`, used for `Ш(11a1)[11]` in
  `Index11.ShaEleven`, covers only a split node.
  - Missing: the nonsplit-node analogue.
  - At `w ∣ 3` the condition holds (`E₉₉(ℚ₃)[11] = 0`, proved).
- `descentClassesVanishAt_of_inert` would give every `p` at inert places. The Heegner hypothesis,
  however, forces 3 and 11 to split in `K`.

**To finish `FormalConjectures.StrongBSD E₉₉`** through `strongBSD_E99_iff_odd`, three things are
needed:
1. (M1)–(M5) for a Heegner system at every `p ∉ {2, 3, 5, 11}`;
2. the two nonsplit local lemmas and the additive one, at `p = 3, 11`;
3. T013 at `ℓ = 5`.

## 5. Searches behind the absence claims (17 Dec 2026)
- `octo` (scope mathlib + local) returned only Mathlib hits for these queries:
  - "twisted cusp form by quadratic character is modular for Gamma0 of level N times conductor
    squared"
  - "cusp form for Gamma1 invariant under Gamma0 is a cusp form for Gamma0"
  - "Galois equivariant isomorphism between a quadratic twist …"
  - "mod p Galois representation of a quadratic twist is surjective"
  - "torsion of order prime to the residue characteristic injects into the reduction …"
  - "kernel of reduction … no prime-to-p torsion"
  - "local torsion of elliptic curve over completion is trivial"
  - "nonsplit multiplicative reduction points … torus of order q plus one"
  - "descent classes vanish at a place of nonsplit multiplicative reduction"
  - "ring class field of conductor 3 contains square root of −3 genus field"
- Grep listings:
  - `descentClassesVanishAt` over `TauTrack/` gives 19 theorems, one of them this lane's, listed
    by `grep -rn "^theorem .*descentClassesVanishAt"`: good reduction, local torsion, split
    multiplicative (with and without the Tamagawa form), split node, inert, prime-power
    discriminant, and the curve-specific instances. None is for nonsplit or additive reduction at
    `p`.
  - `nonsplit` (case-insensitive) in `TauTrack/Kolyvagin/` and `TauTrack/LocalTamagawa/`: no file.
  - `DescentClassesVanishAt` in `.lake/packages/TauCeti/TauCeti`: no file.
  - `ringClassFieldOf K 3`, `genusField`, `genus_field` over `TauTrack/` and TauCeti: no match.
  - `yHeegner` outside `Level11HeegnerSystem.lean`: no match. `open private` in `TauTrack/`: no
    match.

## 6. Commits on `lane/bsd99-2`
- `46d0157e` `RhoBar99.lean`
- `b2fdcd4d` `LocalConditions99.lean`
- `ff735296` `MinusPart99.lean`
- `27df9bd6` `HeegnerPoint99.lean`
- `7de1d00f` `TwistedDescent99.lean`
- `cb8b03d2` `Kolyvagin99.lean`, `bsd99_heegner.py`
- this document
