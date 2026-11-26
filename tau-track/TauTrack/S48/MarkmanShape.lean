module

public import TauTrack.S47.WeilFamily
import Mathlib.Tactic

/-!
# The shape of Markman's theorem, with semiregularity as a named input

Markman's proof that the Weil classes are algebraic has two sides (`docs/S48-PLAN.md` §2.3).

* **The Hodge side.** On an abelian variety of Weil type of signature `(n, n)` the Weil classes are Hodge classes, and
  they stay Hodge on the whole family. This is S47's `weilClasses_circle_iff`, a theorem.
* **The algebraic side.** At the special member `X × X̂` the Weil classes come from a sheaf `E` (Orlov's equivalence
  applied to secant sheaves), and `E` is semiregular. The semiregularity theorem (Buchweitz and Flenner) says that a
  semiregular sheaf deforms to every member of a connected family on which its class stays of Hodge type. This is not
  in any library; it enters here as a hypothesis.

In S47's coordinates: `K ⊗ ℝ = ℂ`, the space is `ℂ^{p+q}`, the members of the family are the complex structures
`Jfam p q P` for invertible `P`, and the Weil classes are the real and imaginary parts of the `K`-determinant.

* `WClass p q`: real classes of degree `p + q` (real-valued functions of `p + q` vectors); `weilRe`, `weilIm`.
* `IsHodgeAt P φ`: `φ` is fixed by the Deligne circle of the member `P`.
* `isHodgeAt_weil_iff`: **the two Weil classes are Hodge at a member iff `p = q`** (S47, restated).
* `fixed_iff_weight_eq_zero`: a non-zero complex-valued class on which the circle acts through `e^{iwθ}` (weight
  `w = a − b` for a class of type `(a, b)`) is fixed by the circle iff `w = 0`.
* `weilForm_weight`: the `K`-determinant has weight `p − q` at every member.
* `SemiregularTransport Fam Alg φ`: **the named input**: if `φ` is Hodge at every member of `Fam`, it is algebraic at
  every member of `Fam`.
* `weil_algebraic_of_semiregularTransport`: **the shape of Markman's theorem**: for signature `(n, n)`, semiregular
  transport of the two Weil classes implies that they are algebraic at every member of the family.
* `not_weil_algebraic_of_ne`: for signature `(p, q)` with `p ≠ q`, if algebraic classes are Hodge classes then the
  two Weil classes are not both algebraic at any member.

`Alg P` (the algebraic classes at the member `P`) is a parameter: no library has a cycle class map into these
spaces. Nothing here proves that any class is algebraic. S48 stage 13(a) (`docs/S48-PROGRESS.md`).
-/

@[expose] public section

namespace TauTrack.S48

open TauTrack.S47 Matrix Complex

section Weight

/-- `e^{iwθ} = 1` for every real `θ` iff `w = 0`. -/
theorem exp_weight_eq_one_iff (w : ℤ) : (∀ θ : ℝ, exp ((w : ℂ) * (θ * I)) = 1) ↔ w = 0 := by
  constructor
  · intro h
    by_contra hw
    have hwR : (w : ℝ) ≠ 0 := by exact_mod_cast hw
    have h1 := h (Real.pi / (w : ℝ))
    have harg : (w : ℂ) * (((Real.pi / (w : ℝ) : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I := by
      push_cast
      field_simp
    rw [harg, exp_pi_mul_I] at h1
    norm_num at h1
  · rintro rfl θ
    simp

/-- **A class of weight `w` is fixed by the circle iff `w = 0`.** Here `φ` is a complex-valued function on a set
with an action `h(θ)` of the circle, `φ(h(θ)x) = e^{iwθ}·φ(x)`, and `φ` is not identically zero. For a class of type
`(a, b)` the weight is `a − b`, so the classes fixed by the circle are those of type `(a, a)`. -/
theorem fixed_iff_weight_eq_zero {X : Type*} (h : ℝ → X → X) (φ : X → ℂ) (w : ℤ)
    (hw : ∀ θ x, φ (h θ x) = exp ((w : ℂ) * (θ * I)) * φ x) (hne : ∃ x, φ x ≠ 0) :
    (∀ θ x, φ (h θ x) = φ x) ↔ w = 0 := by
  rw [← exp_weight_eq_one_iff]
  constructor
  · intro hfix θ
    obtain ⟨x, hx⟩ := hne
    have h1 := hfix θ x
    rw [hw] at h1
    exact mul_right_cancel₀ hx (h1.trans (one_mul _).symm)
  · intro hone θ x
    rw [hw, hone, one_mul]

end Weight

section Shape

variable (p q : ℕ)

/-- Real classes of degree `p + q` on `ℂ^{p+q}`: real-valued functions of `p + q` vectors. -/
abbrev WClass := (Fin p ⊕ Fin q → (Fin p ⊕ Fin q → ℂ)) → ℝ

/-- **The first Weil class**: the real part of the `K`-determinant. -/
noncomputable def weilRe : WClass p q := fun v => (weilForm p q v).re

/-- **The second Weil class**: the imaginary part of the `K`-determinant. -/
noncomputable def weilIm : WClass p q := fun v => (weilForm p q v).im

variable {p q}

/-- **`φ` is a Hodge class at the member `P`**: it is fixed by the Deligne circle of the complex structure
`Jfam p q P`. -/
def IsHodgeAt (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (φ : WClass p q) : Prop :=
  ∀ (θ : ℝ) (v : Fin p ⊕ Fin q → (Fin p ⊕ Fin q → ℂ)),
    φ (fun k => deligneCircle (Jreal P) θ (v k)) = φ v

/-- **The two Weil classes are Hodge at a member iff the signature is `(p, p)`** (S47's `weilClasses_circle_iff`). -/
theorem isHodgeAt_weil_iff {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) :
    IsHodgeAt P (weilRe p q) ∧ IsHodgeAt P (weilIm p q) ↔ p = q := by
  rw [← weilClasses_circle_iff hP]
  constructor
  · rintro ⟨h1, h2⟩ θ v
    exact ⟨h1 θ v, h2 θ v⟩
  · intro h
    exact ⟨fun θ v => (h θ v).1, fun θ v => (h θ v).2⟩

/-- **The `K`-determinant has weight `p − q`**: the Deligne circle of every member multiplies it by `e^{i(p−q)θ}`. -/
theorem weilForm_weight {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (hP : IsUnit P.det) (θ : ℝ)
    (v : Fin p ⊕ Fin q → (Fin p ⊕ Fin q → ℂ)) :
    weilForm p q (fun k => deligneCircle (Jreal P) θ (v k)) =
      exp ((((p : ℤ) - (q : ℤ) : ℤ) : ℂ) * (θ * I)) * weilForm p q v := by
  simp_rw [deligneCircle_Jreal, weilForm_mulVec, det_circleMat_Jfam_eq_exp hP]
  push_cast
  rfl

/-- **Semiregular transport**, the named input. `Fam` is a set of members, `Alg P` the algebraic classes at `P`. The
statement: if `φ` is a Hodge class at every member of `Fam`, then it is algebraic at every member of `Fam`.

For the Weil classes on the family of Weil type through `X × X̂` this is Markman's theorem that his sheaf is
semiregular, with the semiregularity theorem of Buchweitz and Flenner. It is a statement about one class: for every
class it would be the variational Hodge conjecture. -/
def SemiregularTransport (Fam : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ))
    (Alg : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ → Set (WClass p q)) (φ : WClass p q) : Prop :=
  (∀ P ∈ Fam, IsHodgeAt P φ) → ∀ P ∈ Fam, φ ∈ Alg P

/-- **The shape of Markman's theorem.** For signature `(n, n)`: if the two Weil classes have semiregular transport
along a family of members, they are algebraic at every member. The hypothesis "Hodge at every member" of the
transport is discharged by S47's theorem. -/
theorem weil_algebraic_of_semiregularTransport {n : ℕ}
    {Fam : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)} (hFam : ∀ P ∈ Fam, IsUnit P.det)
    {Alg : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ → Set (WClass n n)}
    (hRe : SemiregularTransport Fam Alg (weilRe n n))
    (hIm : SemiregularTransport Fam Alg (weilIm n n)) :
    ∀ P ∈ Fam, weilRe n n ∈ Alg P ∧ weilIm n n ∈ Alg P := fun P hP =>
  ⟨hRe (fun Q hQ => ((isHodgeAt_weil_iff (hFam Q hQ)).2 rfl).1) P hP,
    hIm (fun Q hQ => ((isHodgeAt_weil_iff (hFam Q hQ)).2 rfl).2) P hP⟩

/-- **The signature condition is necessary.** If `p ≠ q` and the algebraic classes at a member are Hodge classes
there, the two Weil classes are not both algebraic at that member. -/
theorem not_weil_algebraic_of_ne (hpq : p ≠ q) {P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hP : IsUnit P.det) {AlgP : Set (WClass p q)} (hAlg : ∀ φ ∈ AlgP, IsHodgeAt P φ) :
    ¬ (weilRe p q ∈ AlgP ∧ weilIm p q ∈ AlgP) := fun h =>
  hpq ((isHodgeAt_weil_iff hP).1 ⟨hAlg _ h.1, hAlg _ h.2⟩)

end Shape

end TauTrack.S48
