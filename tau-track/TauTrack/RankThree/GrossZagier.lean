/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PeriodBridge.Basic
import TauTrack.Heegner.CMPoints
import TauTrack.GrossZagier.RankinSelbergOne
import TauCeti.NumberTheory.BinaryQuadraticForm.Content

/-!
# The Gross–Zagier formula, as a hypothesis on a period bridge

Let `W/ℚ` be an elliptic curve and `B : PeriodBridge N W`: a weight-2 cusp form `f = B.f` on
`Γ₀(N)` with `aₙ(f) = aₙ(W)` for every `n`, and `param = exp_W ∘ 𝓔_f : ℍ → W(ℂ)`, invariant under
`Γ₀(N)`. Let `D < 0` be a fundamental discriminant prime to `N`, `K = ℚ(√D)`, and `β` an integer
with `β² ≡ D (mod 4N)` (the Heegner hypothesis: every prime dividing `N` splits in `K`).

**Heegner points.** A *Heegner system* (`IsHeegnerSystem N β Q`) is a family `Q₁, …, Q_h` of
primitive positive definite forms `[a, b, c]` of discriminant `D` with `N ∣ a` and
`b ≡ β (mod 2N)`, one in each proper equivalence class (`PosDefProperClass |D|`, which is
`Pic(O_K)`: TauCeti's `posDefProperClassEquivPic`). The roots `τ_{Qᵢ} = (−b + √D)/(2a)`
(`BinaryQuadraticForm.root`) are the Heegner points `(ℂ/𝔞ᵢ → ℂ/𝔞ᵢ𝔫⁻¹)` of `X₀(N)` with the single
Heegner ideal `𝔫 = (N, (−β + √D)/2)`, one for each class `[𝔞ᵢ] ∈ Pic(O_K)` (B. Gross and
D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986), §II.1;
B. Gross, W. Kohnen and D. Zagier, Math. Ann. 278 (1987), §I.1: `Q_{D,N,β}/Γ₀(N) → Q_D/SL₂(ℤ)` is
a bijection). `heegnerTrace B Q = Σᵢ param(τ_{Qᵢ}) ∈ W(ℂ)`.

**`GrossZagier B`** states: for every such `D`, `β` and Heegner system, if the Heegner trace has
finite order then `d/ds [L(f, s) · L(f ⊗ χ_D, s)]` vanishes at `s = 1`. It is a theorem:

* *The sum is the Galois trace of one Heegner point.* The Heegner points `xᵢ ∈ X₀(N)(H)`, `H` the
  Hilbert class field of `K`, form one orbit under `Gal(H/K) ≅ Pic(O_K)` (Shimura reciprocity,
  `σ_𝔟 x(𝔞, 𝔫) = x(𝔞𝔟⁻¹, 𝔫)`). Changing `Qᵢ` within its `SL₂(ℤ)`-class, keeping `N ∣ a` and
  `b ≡ β`, moves `τ_{Qᵢ}` by `Γ₀(N)` (the GKZ bijection) and leaves `param(τ_{Qᵢ})` unchanged
  (`param_smul`).
* *`param` is a modular parametrisation defined over `ℚ`.* `param_smul` puts `2πi Λ_f` inside
  `Λ_W` (`PeriodBridge.omegaLattice_le`). If `φ : X₀(N) → E'` is the optimal parametrisation with
  Manin constant `c`, then `Λ_{E'} = c · 2πi Λ_f` and `param = ψ ∘ φ` with `ψ : E' → W` the
  isogeny `z ↦ z/c` of complex tori. Then `ψ*ω_W = c⁻¹ ω_{E'}` with `c ∈ ℚ^×`, so `ψ^σ − ψ` pulls
  `ω_W` back to `0` for every `σ ∈ Gal(ℚ̄/ℚ)` and vanishes: `ψ` is defined over `ℚ`. So
  `Σᵢ param(τ_{Qᵢ})` is the image under `W(K) ↪ W(ℂ)` of
  `y_K = Tr_{H/K} param(x₁) ∈ W(K)`. If `N` is a proper multiple of the conductor `M` of `W`
  (the newform `f` is then of level `M`), the Heegner points of level `N` map to those of level
  `M` with the same `β mod 2M`, and the sums agree.
* *Torsion.* `W(K) → W(ℂ)` is an injective group homomorphism, so `y` has finite order in `W(ℂ)`
  exactly when `y_K` has finite order in `W(K)`; then the canonical height `ĥ(y_K)` is `0`.
* *The formula.* `L(W/K, s) = L(f, s) · L(f ⊗ χ_D, s)` (`(N, D) = 1`), and
  `L′(W/K, 1) = c_{W,K} · ĥ(y_K)` with `c_{W,K} ≠ 0`: Gross–Zagier (1986), Theorem V.2.1, under
  their standing hypotheses on `D`, and S.-W. Zhang (2001) and X. Yuan, S.-W. Zhang and W. Zhang,
  *The Gross–Zagier formula on Shimura curves*, Ann. of Math. Stud. 184 (2013), in general.
  Replacing `φ` by `ψ ∘ φ` multiplies `ĥ` by `deg ψ`.

The conclusion `L′(f ⊗ χ_D, 1) = 0` is not part of the statement; the rule of `Rule.lean` derives
it from `L(f, 1) ≠ 0` and the root number `−1` of `f ⊗ χ_D`.

The corpus's `HeegnerBridge.IsHeegnerPoint` describes a Heegner point by the two `j`-invariants
`j(τ) = j(𝔞)`, `j(Nτ) = j(𝔞𝔫⁻¹)`, which do not tell `𝔫` from `𝔫̄` when `[𝔫]` has order at most two
(its Heegner systems assume `[𝔫] ≠ [𝔫̄]`); at `N = 37`, `D = −139` the ideal
`𝔫 = ((3 + √−139)/2)` is principal. The residue `β` fixes `𝔫`, which is why the forms of
`Heegner/CMPoints.lean` are used here.
-/

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.BinaryQuadraticForm CongruenceSubgroup
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open scoped MatrixGroups

noncomputable section

namespace TauTrack.RankThree

variable {n : ℕ} [NeZero n]

/-- A primitive positive definite form of discriminant `−n`, as a positive definite form. -/
abbrev toPosDef (Q : ↥(posDef n ⊓ primitiveForms (-(n : ℤ)))) : posDef n :=
  ⟨Q, inf_le_left (b := primitiveForms (-(n : ℤ))) Q.property⟩

/-- The Heegner point `τ_Q = (−b + √−n)/(2a)` of a form `Q = [a, b, c]`. -/
abbrev heegnerPoint (Q : ↥(posDef n ⊓ primitiveForms (-(n : ℤ)))) : ℍ := root (toPosDef Q)

/-- **A Heegner system of level `N` and residue `β`**: primitive positive definite forms
`Q₁, …, Q_h = [a, b, c]` of discriminant `−n` with `N ∣ a` and `b ≡ β (mod 2N)`, exactly one in each
proper equivalence class. -/
def IsHeegnerSystem (N : ℕ) (β : ℤ) {h : ℕ}
    (Q : Fin h → ↥(posDef n ⊓ primitiveForms (-(n : ℤ)))) : Prop :=
  (∀ i, TauTrack.Heegner.IsHeegner N (toPosDef (Q i)) ∧ (Q i).val.b ≡ β [ZMOD 2 * N]) ∧
    Function.Bijective fun i ↦ (Quotient.mk _ (Q i) : PosDefProperClass n)

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- **The Heegner trace** `y = Σᵢ param(τ_{Qᵢ}) ∈ W(ℂ)`. -/
def heegnerTrace (B : PeriodBridge N W) {h : ℕ}
    (Q : Fin h → ↥(posDef n ⊓ primitiveForms (-(n : ℤ)))) : (W.baseChange ℂ).toAffine.Point :=
  ∑ i, B.param (heegnerPoint (Q i))

/-- **The Gross–Zagier formula for the period bridge `B`, in the direction used**: for every
fundamental discriminant `D < 0` prime to `N`, every `β` with `β² ≡ D (mod 4N)` and every Heegner
system `Q`, if the Heegner trace has finite order in `W(ℂ)`, then
`d/ds [L(f, s) · L(f ⊗ χ_D, s)]` vanishes at `s = 1`. -/
def GrossZagier (B : PeriodBridge N W) : Prop :=
  ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D), D < 0 →
    Nat.Coprime N D.natAbs → ∀ β : ℤ, β ^ 2 ≡ D [ZMOD 4 * N] →
    ∀ (h : ℕ) (Q : Fin h → ↥(posDef D.natAbs ⊓ primitiveForms (-(D.natAbs : ℤ)))),
      IsHeegnerSystem N β Q →
      (∃ m : ℕ, 0 < m ∧ m • heegnerTrace B Q = 0) →
      deriv (fun s ↦ ModularForm.L two_pos B.f s * ModularForm.L two_pos (twistChiD N hD B.f) s)
        1 = 0

end TauTrack.RankThree
