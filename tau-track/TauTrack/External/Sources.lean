/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.Vocabulary
public import TauTrack.Corners.InertTwists.GrossCentral

/-!
# The cited theorems, as propositions

Each definition below is a proposition about every elliptic curve over ℚ that satisfies the
hypotheses of a theorem in the literature. None of them is proved in this repository and none
is an axiom: a theorem that uses one takes it as a hypothesis. None of the four statements
mentions the twist families or their amplitudes.

## Conventions

* `CentralValue E r` says that `L(E, 1) / Ω_E = r` for a rational number `r`, where `Ω_E` is
  Tau Ceti's `minimalRealPeriod`: the integral of `|ω|` over `E(ℝ)` for the invariant
  differential of a global minimal equation, positive by `minimalRealPeriod_pos`. This is the
  Néron period of the sources. Every statement below is about the valuation at an odd prime,
  which a factor `2` in the period would not change.
* The order of `Ш(E)[p^∞]` is read as the `p`-part of `Nat.card E.sha`, so each formula carries
  `Finite E.sha` as a hypothesis where its source proves the finiteness of `Ш(E)[p^∞]`.
* `c_v` is the Tamagawa number at `v`, and their product is Tau Ceti's `tamagawaProduct`.
* The mod `p` representation of `E` is surjective: `TauTrack.Kolyvagin.RhoBarSurjective E p`.

## Where the Lean hypotheses are stronger than the source's

A stronger hypothesis gives a weaker statement, which the source still implies.

* **Ramification.** The sources ask for a prime `ℓ ≠ p` exactly dividing the conductor at which
  the mod `p` representation is ramified. `RamifiedMultiplicative E p` asks for a prime `ℓ ≠ p`
  of multiplicative reduction with `p ∤ v_ℓ(Δ_min)`. At a prime `ℓ ≠ p` of multiplicative
  reduction the two conditions are equivalent, by Tate's uniformisation; the equivalence is
  used in this form in the proof of Lemma 2.8 of Banwait–Huang.
* **Irreducibility.** Where a source asks for an irreducible mod `p` representation, the
  statement here asks for a surjective one. In `AdditiveTwistFormula` the source's condition is
  on `E` and the condition here is on the twist `W`: the two representations differ by a
  quadratic character, so one is irreducible exactly when the other is.
* **Twists.** `TwistBy E W D` presents the quadratic twist by an integral equation
  `x² − t x + n` of discriminant `D`, through Tau Ceti's `quadraticTwistOf`, the twist of a
  Weierstrass curve by the quadratic algebra with that equation. The sources ask that the
  twist be prime to the conductor `N` of `E`: `(d, N) = 1` for the twist by `ℚ(√d)` in [BH],
  and discriminant prime to `N p` in [BSTW]. Here every prime dividing `D` is a prime of good
  reduction for `E`, which is `(D, N) = 1`.

## How two clauses of the sources are read

* Corollary 10.2 of [BSTW] is stated for any abelian variety associated with the newform, so
  for an elliptic curve it applies to the curve itself and not only to a chosen curve of its
  isogeny class.
* The last sentence of that corollary, "the same holds for `g ⊗ χ_K`", is read as the
  corollary for the twisted form, with its hypothesis on the order of vanishing taken for the
  twist. This is how case (4) of Proposition 2.9 of [BH] applies it: the only hypothesis there
  on a central value is `L(E_d, 1) ≠ 0`. In the four families of this folder the base curves
  also have `L(E, 1) ≠ 0`.

## Sources

* [SW] W. Stein, C. Wuthrich, *Algorithms for the arithmetic of elliptic curves using Iwasawa
  theory*, Math. Comp. 82 (2013), no. 283, 1757–1792.
* [SU] C. Skinner, E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014),
  1–277.
* [Sk] C. Skinner, *Multiplicative reduction and the cyclotomic main conjecture for GL₂*,
  Pacific J. Math. 283 (2016), 171–200.
* [BSTW] A. Burungale, C. Skinner, Y. Tian, X. Wan, *Zeta elements for elliptic curves and
  applications*, arXiv:2409.01350v2. A preprint.
* [BH] B. Banwait, X. Huang, *On the identification of elliptic curves that admit infinitely
  many twists satisfying the Birch–Swinnerton-Dyer conjecture*, arXiv:2601.16044v3.
-/

@[expose] public section

open WeierstrassCurve
open TauTrack.Corners.InertTwists TauTrack.Kolyvagin

namespace TauTrack.External

/-! ## The quantities in the formula -/

section Quantities

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- `L(E, 1) / Ω_E = r`: the L-series of `E` has an entire continuation, and the value at `1` of
every entire continuation, divided by the real period, is the rational number `r`. -/
def CentralValue (r : ℚ) : Prop :=
  (∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ) ∧
    ∀ F : ℂ → ℂ, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ →
      centralRatio E F = (r : ℝ)

/-- The order of the torsion subgroup of `E(ℚ)`. -/
noncomputable def torsionOrder : ℕ := Nat.card (AddCommGroup.torsion E.toAffine.Point)

/-- The upper bound at `p`: `v_p(#Ш · ∏ c_v) ≤ v_p(r · #E(ℚ)_tors²)`. -/
def UpperAt (p : ℕ) (r : ℚ) : Prop :=
  ((Nat.card E.sha).factorization p : ℤ) + (E.tamagawaProduct (R := ℤ)).factorization p ≤
    padicValRat p r + 2 * (torsionOrder E).factorization p

/-- The formula at `p` without a torsion term: `v_p(r) = v_p(#Ш · ∏ c_v)`. This is the form in
which [SU] and [BSTW] state it; under their hypotheses `E(ℚ)` has no `p`-torsion. -/
def FormulaAt (p : ℕ) (r : ℚ) : Prop :=
  padicValRat p r =
    ((Nat.card E.sha).factorization p : ℤ) + (E.tamagawaProduct (R := ℤ)).factorization p

/-- The formula at `p` with the torsion term: `v_p(r · #E(ℚ)_tors²) = v_p(#Ш · ∏ c_v)`. This is
part (4) of Definition 2.3 of [BH] in analytic rank zero. -/
def FormulaTorsionAt (p : ℕ) (r : ℚ) : Prop :=
  padicValRat p r + 2 * (torsionOrder E).factorization p =
    ((Nat.card E.sha).factorization p : ℤ) + (E.tamagawaProduct (R := ℤ)).factorization p

/-- A prime `ℓ ≠ p` of multiplicative reduction with `p ∤ v_ℓ(Δ_min)`. -/
def RamifiedMultiplicative (p : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ℓ ≠ p ∧ MultiplicativeAt E ℓ ∧ ¬ p ∣ minimalDiscVal E ℓ

end Quantities

/-- `W` is the quadratic twist of `E` by the quadratic field of discriminant `D`. -/
structure TwistBy (E W : WeierstrassCurve ℚ) (D : ℤ) : Prop where
  fundamental : Int.IsFundamentalDiscr D
  ne_one : D ≠ 1
  model : ∃ t n : ℤ, t ^ 2 - 4 * n = D ∧ W = E.quadraticTwistOf (t : ℚ) (n : ℚ)

/-! ## The four statements -/

/-- **Kato's bound**, as Theorem 8.1 of [SW], attributed there to Kato, Perrin-Riou and
Schneider. If `L(E, 1) ≠ 0` then `Ш(E)` is finite and its order divides
`C · (L(E, 1)/Ω_E) · #E(ℚ)_tors² / ∏ c_v`, where `C` is a product of a power of `2`, of powers
of primes of additive reduction and of powers of primes `p` whose mod `p` representation is not
surjective. Equivalently, the upper bound holds at every other prime. -/
def KatoBound : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℚ), CentralValue E r → r ≠ 0 →
    Finite E.sha ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ AdditiveAt E p → RhoBarSurjective E p → UpperAt E p r

/-- **The formula at a good ordinary prime**, Theorem 2(a) of the introduction of [SU]
(Theorem 3.6.11 in the numbering of the preprint). Let `p` be odd, of good ordinary reduction
for `E`, with a surjective mod `p` representation and a prime `ℓ ≠ p` exactly dividing the
conductor at which that representation is ramified. If `L(E, 1) ≠ 0` then
`|L(E, 1)/Ω_E|_p⁻¹ = #Ш(E)[p^∞] · ∏ c_ℓ`, the Tamagawa numbers taken in their `p`-parts.
Theorem C of [Sk] gives the same formula for `p ≥ 3` with an irreducible mod `p`
representation in place of a surjective one. -/
def OrdinaryFormula : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime] (r : ℚ),
    p ≠ 2 → OrdinaryAt E p → RhoBarSurjective E p → RamifiedMultiplicative E p →
    CentralValue E r → r ≠ 0 → Finite E.sha → FormulaAt E p r

/-- **The formula at a supersingular prime, for a twist**, the last sentence of Corollary 10.2
of [BSTW] in analytic rank zero, for an elliptic curve. Let `E` have squarefree conductor `N`,
let `p ∤ 2N` be a prime with `a_p(E) = 0`, and let `W` be the twist of `E` by a quadratic field
of discriminant prime to `N p`. If `L(W, 1) ≠ 0` then `Ш(W)[p^∞]` is finite and
`|L(W, 1)/Ω_W|_p⁻¹ = |#Ш(W)[p^∞] · ∏ c_ℓ|_p⁻¹`. -/
def SupersingularFormula : Prop :=
  ∀ (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] (D : ℤ)
    (p : ℕ) [Fact p.Prime] (r : ℚ),
    IsSemistable ℤ E → p ≠ 2 → GoodAt E p → ap E p = 0 →
    TwistBy E W D → (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : ℤ) ∣ D → GoodAt E ℓ) → ¬ (p : ℤ) ∣ D →
    CentralValue W r → r ≠ 0 → Finite W.sha → FormulaAt W p r

/-- **The formula at a prime dividing the twist**, case (1) of Proposition 2.9 of [BH]. Its
proof there applies Theorem 9.21(c) of [BSTW] to the field of the twist and then Kato's descent
in rank zero. Let `E` be semistable of conductor `N`, let `p ≥ 5` be a prime of good ordinary
reduction for `E` with an irreducible mod `p` representation, and let `W` be the twist of `E`
by a quadratic field whose discriminant is prime to `N` and divisible by `p`. If
`L(W, 1) ≠ 0` then the formula holds at `p` for `W`. Case (1) has no further hypothesis. -/
def AdditiveTwistFormula : Prop :=
  ∀ (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] (D : ℤ)
    (p : ℕ) [Fact p.Prime] (r : ℚ),
    IsSemistable ℤ E → 5 ≤ p → OrdinaryAt E p → RhoBarSurjective W p →
    TwistBy E W D → (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : ℤ) ∣ D → GoodAt E ℓ) → (p : ℤ) ∣ D →
    CentralValue W r → r ≠ 0 → Finite W.sha → FormulaTorsionAt W p r

/-- The four statements together. `kato` and `ordinary` are published; `supersingular` and
`additive` rest on the preprint [BSTW]. -/
structure Cited : Prop where
  kato : KatoBound
  ordinary : OrdinaryFormula
  supersingular : SupersingularFormula
  additive : AdditiveTwistFormula

/-! ## The central value in the families -/

/-- The evaluation `L(W, 1) / Ω_W = (A / 2)²` of `GrossCentral`, as a `CentralValue`. -/
theorem centralValue_of_gross {q : ℕ} {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ}
    (G : GrossCentral q W A) : CentralValue W (((A / 2 : ℤ) : ℚ) ^ 2) :=
  ⟨G.entire, fun F hF => by rw [G.value hF]; push_cast; rfl⟩

end TauTrack.External
