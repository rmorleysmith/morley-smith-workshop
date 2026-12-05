# S73, the Galois strand: handover to the main roadmap session (5 Dec 2026)

S73 opened as a Navier–Stokes probe (ROADMAP S73). Its genus-two round grew a strand on
Eisenstein congruences and Ribet's lemma. The owner asked on 5 Dec 2026 for that strand to move to
the main roadmap session, since it belongs with the L-functions and Galois work (S40, S42, S71,
`ZETA12-GALOIS-TABLE.md`). S73 itself goes back to the flow probe (`S73-PLAN.md` §8, Hopf
fibrations as flows). This note says what exists, where it is, how it fits together, and the next
step the owner wants: turning the walk's non-split lattices into Selmer classes.

## 1. What is in Lean

All of it uses standard axioms and has no `sorry`. Folder `tau-track/TauTrack/S73/`.

| File | Headline statements | `S73-PLAN.md` |
|---|---|---|
| `FiveFourCongruence`, `FiveFourFricke` | `5.4.a.a = η⁴(z)η⁴(5z) ≡ E₄(z) − E₄(5z)` mod 13; Fricke sign and root number `+1` | §7.5 |
| `ElevenFourCongruence`, `ElevenFourEigen`, `ElevenFourFricke` | `11.4.a.a` is a Hecke eigenform, `≡ E₄(z) − E₄(11z)` mod `(61, √3 − 8)`; Fricke `+1` | §7.4 |
| `EisensteinGalois` | `five_four_galois`, `eleven_four_galois`: a representation of `Gal(L/ℚ)` over `𝔽_ℓ` with those Frobenius polynomials has `ρ^{ss} ≅ 1 ⊕ χ̄³` (TauCeti's Chebotarev, Brauer–Nesbitt; Deligne's `ρ̄_f` cited) | §7.6 |
| `RibetWalk` | `ribet_lemma`, `ribet_lemma_both`, `ribet_lemma_of_span_eq_top`, `ribet_lemma_of_stable_line`; witness `principal_ribet`. Any DVR, any monoid, no condition on the residual characters | §7.7 |
| `SiegelWalk` | `siegel_ribet`, `siegel_ribet_of_span_eq_top`, `siegel_ribet_witness`: Siegel parabolic, matrix Riccati defect, needs `2 ≠ 0` | §7.8 |
| `KlingenWalk` | `klingen_ribet`, `klingen_ribet_of_span_eq_top`, `klingen_ribet_witness_genusTwo`: Klingen parabolic, paramodular lattices, any residue characteristic | §7.9 |
| `IsotropicWalk` | `isotropic_ribet`, `isotropic_ribet_keeps`, `isotropic_ribet_witness_genusThree`: any isotropic `r`-plane | §7.10, §7.11 |
| `CoisoWalk`, `SiegelCharTwo` | `isotropic_ribet_co`: every residue characteristic, conclusion "no coisotropic stable complement"; `exRep_not_symSplit`, `siegel_charTwo_padic`: that conclusion is sharp at `2` | §7.12 |
| `OddOrder` | `isotropic_ribet_of_card` (odd-order criterion), `isotropic_ribet_galois`, `isotropic_ribet_diagonal`, `isotropic_ribet_field`, `isotropic_ribet_subsingleton` | §7.13, §7.14 |
| `RhoTwoTorsion` | `card_gal_twoCubic` (`S₃` over `ℚ`), `card_gal_twoCubic_K3` (`C₃` over `ℚ(√−3)`), `gal_K3_root`, `add_cm` (CM matrix `[[0, 1], [1, 1]]` on `E_ρ[2]`), `isotropic_ribet_cm_two` | §7.15 |

Other records: PROOF-OUTLINES (S73 sections, steps 1–11 of the last one), STRUCTURES 1.44–1.48,
the ROADMAP S73 row, and the `ZETA12-GALOIS-TABLE.md` lead "Ribet's lemma at `ℓ = 2`".

## 2. How the pieces fit: three steps

This is the classical route from L-values to Selmer groups. Credit goes to Ribet (1976, the
lattice construction), Mazur–Wiles, Harder (congruences of Eisenstein type in genus two), Urban
(2001, *Selmer groups and the Eisenstein–Klingen ideal*), Bellaïche–Chenevier (2009, higher rank)
and Skinner–Urban (2014).

1. **L-value to congruence.** A cusp form is congruent to an Eisenstein series modulo a prime that
   divides a normalised L-value. Ours: levels 5 and 11 in weight 4 (§7.4–§7.5). In genus two, the
   Harder-type congruence `ε ⊕ ρ_g ⊕ ε⁴` mod 13 of Dummigan–Pacetti–Rama–Tornaría has the Klingen
   shape.
2. **Congruence to a non-split lattice.** Ribet's lemma, by our walk along lattices. In Lean for
   `GL₂`, both parabolics of `GSp₄` and any isotropic plane. It holds in every residue
   characteristic, with the exact obstruction at `2` (odd-order criterion, CM planes).
3. **Non-split lattice to Selmer class.** The non-split reduction is an extension of characters,
   so it gives a class in `H¹(G_ℚ, 𝔽_ℓ(χ̄^{±3}))`. It is a Selmer class once the local conditions
   hold. **Not started.**

## 3. Step 3: proposed brief

- **Example.** `5.4.a.a` modulo 13, then `11.4.a.a` modulo `(61, √3 − 8)`. `ribet_lemma_both`
  gives both orders of the extension, so both twists `χ̄³` and `χ̄^{−3}` are available.
- **Away from `ℓN`.** `ρ_f` is unramified at `q ∤ ℓN`. Every walk lattice is a conjugate of `ρ`, so
  inertia at `q` acts trivially on it, and the class restricts to `0` on inertia. In the abstract
  setting of `RibetWalk` this is a small lemma: a subgroup on which `ρ` is trivial acts trivially on
  every walk lattice. It is a natural first target.
- **At `q ∣ N`.** This needs the local shape of `ρ_f` at `5` or `11` (Steinberg at prime level,
  weight 4). It is cited, and the cited statement has to be fixed before anything is formalised.
- **At `ℓ`.** Crystalline or Fontaine–Laffaille, `ℓ = 13 > 4`, is the deep part. TauCeti has
  `NumberTheory/SerreWeight.lean`, which is worth reading first.
- **Scan first** (octo plus TauCeti grep, recorded with the date). Mathlib's
  `groupCohomology.H1` and `H1IsoOfIsTrivial` exist (`GroupCohomology/LowDegree.lean`). Also look
  for: inertia and decomposition groups of `Gal(ℚ̄/ℚ)` (TauCeti `NumberField/Frobenius/`), the
  Kummer or Selmer formalism over `ℚ` (S51 and S56 have 2-Selmer groups of elliptic curves), and
  Fontaine–Laffaille.

## 4. Other open items of the strand

- A witness for the Galois forms: a group `H` with `K[ρ(H)] = M(K)` and the required residual shape
  (§7.14). The hom and card forms have witnesses.
- `E_ρ[2]` as a representation on the points themselves (§7.15 proves the root and group-law
  statements separately).
- The `ℓ = 3` row of the table: `E_ρ` is ramified at `3`, the one CM case whose torus has an
  `ℓ`-part.
- Chaining walks: paused, with the reason recorded in §7.11 (b280ab9). Not to be resumed from
  this note.

## 5. Where it touches the main roadmap

- **S40, S42 (Galois and Artin):** step 3 is the first Galois-cohomology object of the corpus that
  comes from a modular form.
- **`ZETA12-GALOIS-TABLE.md`:** the rows `χ₋₄`, `χ₋₃` decide where the odd-order criterion is
  needed. The sign of `E_ρ[2]` is `χ₋₃` itself (§7.15).
- **S56 (27a3):** the 2-descent of `Ш(27a3)[2] = 0` works in the cubic field `ℚ(∛2)` of `E_ρ[2]`.
- **S65 (Siegel Eisenstein Fourier coefficients):** Klingen Eisenstein series are the genus-two
  source of congruences in Urban's and Skinner–Urban's work.
- **S72 P2 (plus space, Waldspurger):** central values of twists, the L-value side of step 1 for
  BSD-type statements.

## 6. Status in the main session

Taken over 5 Dec 2026 as ROADMAP row S74, with account `docs/S74-GALOIS-SELMER.md`. Step 3 (a) is done in Lean: the class in `H¹`, and its condition away from `S` (`TauTrack/GaloisSelmer/`).
