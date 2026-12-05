# S74: the Galois strand, from Eisenstein congruences to Selmer classes (5 Dec 2026)

The S73 side session grew a strand on Eisenstein congruences and Ribet's lemma. On 5 Dec 2026 the owner asked for it to join the
main roadmap with the L-function and Galois work (S40, S42, S71, `ZETA12-GALOIS-TABLE.md`). The owner then confirmed in this
session that we take it over. The handover note `docs/S73-GALOIS-HANDOVER.md` (9c789ec) has the inventory.

## 0. Ownership

- **Ours now (main session):**
  - in `tau-track/TauTrack/S73/`: RibetWalk, SiegelWalk, KlingenWalk, IsotropicWalk, CoisoWalk, OddOrder, RhoTwoTorsion,
    EisensteinGalois, SiegelCharTwo, and the FiveFour*/ElevenFour* congruence files;
  - `S73-PLAN.md` §7.4–§7.15.
- **S73's still:** HopfFlow, the Navier–Stokes and Noether files, and S73-PLAN §8 onwards. S73 no longer edits the files
  above.
- **New work:** `tau-track/TauTrack/GaloisSelmer/`. It imports the S73 files and does not change them.

## 1. The three steps

1. **L-value to congruence.**
   - Cusp form ≡ Eisenstein series modulo a prime dividing an L-value.
   - S73 §7.4–§7.5: `5.4.a.a` mod 13, `11.4.a.a` mod `(61, √3 − 8)`.
2. **Congruence to non-split lattice.**
   - Ribet's lemma by the lattice walk, for `GL₂`, both parabolics of `GSp₄` and isotropic planes, in every residue
     characteristic.
   - S73 §7.7–§7.15.
3. **Non-split lattice to Selmer class.** This batch, below.

## 2. Step 3 (a): the class and the condition away from `S`. Done 5 Dec 2026

In `GaloisSelmer/RibetClass.lean` and `GaloisSelmer/RibetUnramified.lean`, standard axioms, no `sorry`.

- **The class.**
  - For `σ` with upper-triangular reduction `(ā b̄; 0 d̄)`, the function `c(g) = b̄(g)/d̄(g)` is a 1-cocycle of `k(ā/d̄)`
    (`extFun_mem_cocycles₁`).
  - Its class in Mathlib's `H¹` vanishes exactly when the reduction splits (`H1π_extCocycle_eq_zero_iff`).
- **Ribet's lemma, read in `H¹`.**
  - S73's `ribet_lemma` gives a nonzero class in `H¹(G, k(ā/d̄))` (`ribet_class`).
  - The other order gives one in `H¹(G, k(d̄/ā))` (`ribet_class_swap`).
  - Both hold when `K[ρ(G)] = M₂(K)` (`ribet_class_both`).
  - The characters are those of `ρ` itself.
- **What the class sees.**
  - The cocycle of the lattice `P O²` depends on `ρ` only modulo `ϖ · det P` (`extFun_eq_of_dvd`).
  - So the class is inflated from the image of `G` in `GL₂(O/ϖ det P)`. Its splitting field lies in the field cut out by
    `ρ mod ϖ det P`.
- **Away from `S`.**
  - Where `ρ` is trivial, every lattice is trivial, and the cocycle vanishes and is constant on cosets
    (`extFun_mul_of_eq_one`).
  - On `G_K = Gal(Kˢ/K)`, a `ρ` trivial on TauCeti's `inertiaOutsideSubgroup K S` descends to `G_{K,S}`. The nonzero class
    lives in `H¹(G_{K,S}, k(ā/d̄))` (`ribet_class_unramifiedOutside`).
  - The hypothesis follows from `ρ` killing local inertia at each `v ∉ S`, given that `ker ρ` is closed
    (`trivial_on_inertiaOutside_of_local`).
  - This is the unramified condition at every finite place outside `S`.
- **Continuity.**
  - The cocycle is constant on cosets of `{g : ρ(g) ≡ 1 mod ϖ det P}` (`extFun_mul_of_mem_congrSubgroup`).
  - So it is locally constant when that subgroup is open (`isLocallyConstant_extFun`).
  - `H¹` here is abstract group cohomology. Moving the class into TauCeti's continuous cohomology is not done.

For `f` of level `N` and the prime `ℓ`, take `S = {ℓ} ∪ {q ∣ N}`. Then `ρ_f` is unramified outside `ℓN` (Deligne, cited, as
in S73's `EisensteinGalois`).

## 3. Step 3 (b): at `q ∣ N`. Done 5 Dec 2026

In `GaloisSelmer/RibetLocal.lean` and `GaloisSelmer/RibetLocalGalois.lean`, standard axioms, no `sorry`.

- **The local shape** (cited, fixed from sources 5 Dec 2026).
  - For a newform of weight `k`, trivial character and `q ∥ N`, the local component is `π_q ≅ St ⊗ μ`, with `μ` unramified
    and `μ(q) = a_q/q^{(k−2)/2}`. Source: Loeffler–Weinstein, arXiv:1008.2796, read from a search snippet, not the full paper.
  - By Carayol's local–global compatibility (1986, `[memory]`), `ρ_f|_{G_q}` is an extension of `μχ^{k/2−1}` by `μχ^{k/2}`
    (up to convention), with inertia acting unipotently through the tame `ℓ`-adic character.
  - Two consequences are used: `ρ_f` kills wild inertia at `q`, and `ρ_f(I_q)` is unipotent. Both are hypotheses in Lean,
    not proved.
- **Our numbers** (cypari2, 5 Dec 2026).
  - `a_5(5.4.a.a) = −5` and `a_11(11.4.a.a) = −11`, so `μ(Frob_q) = −1` in both.
  - The local characters reduce to `−q² ≡ 1` and `−q ≡ q³` (mod 13 and mod 61), matching `ρ̄^{ss} = 1 ⊕ χ̄³`. In fact
    `q² ≡ −1 mod ℓ` in both cases.
- **The Frobenius criterion** (`law_eq_zero_of_frob`).
  - Let `c` be a cocycle of `k(ψ)`, `t` an element with `ψ(t) = 1`, and `F` an element with `c(F t F⁻¹) = c(t^q)`.
  - Then `ψ(F)c(t) = c(F t F⁻¹) = q c(t)`, so `c(t) = 0` when `ψ(F) ≠ q`.
- **Unipotent inertia** (`res_diag_eq_one_of_unipotent`): if `(ρ(t) − 1)² = 0`, then `ψ(t) = 1`.
- **The tame relation** (`map_frob_conj_eq_pow`).
  - TauCeti's Iwasawa relation `σ τ σ⁻¹ = τ^q` in the tame quotient gives `ρ(σ τ σ⁻¹) = ρ(τ)^q` for any `ρ` trivial on
    wild inertia.
  - By `conj_eq_of_eq` the relation passes to every lattice.
- **Result.**
  - `ribet_class_unramified_at_place` (and `_swap_`): the nonzero Ribet class vanishes on the inertia group at `v` when
    `ψ(Frob_v) ≠ Nv`.
  - `ribet_class_unramified_outside_and_at`: one lattice for both conditions, on `G_K`.
- **The examples** (`examples_at_level`).
  - For the `χ̄³` twist, `ψ(Frob_q) = q³`, and `q³ ≢ q` mod `ℓ` for `(5, 13)` and `(11, 61)`. So the `χ̄³` classes are
    unramified at `q`.
  - For the `χ̄⁻³` twist, `ψ(Frob_q) = q⁻³ = q` exactly when `q⁴ ≡ 1 mod ℓ`. That is Billerey–Menares' condition `N^k ≡ 1`
    for `1 ⊕ χ̄^{k−1}` to arise at prime level `N` (arXiv:1309.3717, abstract).
  - So the criterion is silent for the `χ̄⁻³` class exactly when the congruence exists. There the local `H¹` is the Kummer
    line of `q`, and the class may be ramified at `q`. Which it is, is not decided here.

## 4. Still open in step 3

- **(b′) The `χ̄⁻³` class at `q`.** Decide whether it is ramified at `q`. That needs the position of the walk's line
  relative to the Steinberg line. If ramified, the Selmer structure for that twist is relaxed at `q`, as for Mazur's Eisenstein
  ideal at prime level.
- **(c) At `ℓ`.**
  - The crystalline or Fontaine–Laffaille condition (`ℓ = 13 > 4`, `ℓ = 61`). This is the deep part.
  - Read TauCeti `NumberTheory/SerreWeight.lean` first.
- **(d) Continuous cohomology.**
  - Put the class into TauCeti's `ContinuousCohomology`, so that `finite_H1_galoisGroupS` applies.
- **(e) The examples.**
  - The S73 congruences give `ρ̄^{ss}` over `𝔽_ℓ`, while the walk needs an integral `ρ` over `O`.
  - The bridge is `ρ_f` with values in `O_{f,λ}`, cited, with `K[ρ_f(G_ℚ)] = M₂(K)` by irreducibility (Ribet 1977,
    cited).

## 5. Other open items, carried over from the handover (§4)

- A Galois-form witness.
- `E_ρ[2]` as a representation on the points.
- The `ℓ = 3` row of the table.
- Chaining walks stays paused (S73-PLAN §7.11).

## 6. Classical credit

- Ribet (1976): the lattice construction and the class.
- Mazur–Wiles (1984) and Wiles (1990): Eisenstein ideals.
- Harder: congruences of Eisenstein type in genus two.
- Urban (2001), Bellaïche–Chenevier (2009), Skinner–Urban (2014).
- `[memory]` for the section numbers.
- Our links:
  - the class is read off the walk's lattice, with no topology;
  - the "sees `ρ` modulo `ϖ det P`" lemma replaces the usual compactness argument for continuity and for unramifiedness.
