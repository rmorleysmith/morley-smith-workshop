module

public import TauTrack.Braiding.Cocycle
public import TauTrack.Braiding.Quadratic

/-!
# The twist of an abelian 3-cocycle is a quadratic form (S76)

For an abelian 3-cocycle `(ω, c)` on a commutative group `M` (R-symbols over the associator `ω`,
`Cocycle.lean`), the **twist** `θ(a) = c(a, a)` is a quadratic form whose polar is the
**monodromy** `c(a, b) c(b, a)`:

* `AbelianCocycle.self_mul`: `c(ab, ab) = c(a, a) c(b, b) · c(a, b) c(b, a)`. The associator terms
  of the reverse hexagon at `(a, b, ab)` and the forward hexagons at `(a, a, b)` and `(b, a, b)`
  cancel by the cocycle identity at `(a, b, a, b)`.
* `AbelianCocycle.monodromy`: the double braiding as a bicharacter, for any associator
  (`AbelianCocycle.monodromy_mul_right`).
* `AbelianCocycle.quadForm`: the twist as a `QuadForm`, with polar the monodromy.

Over the trivial associator this is `quadForm` of `Classification.lean`. Over a nontrivial one
(the semion, the carry cocycles of `Cyclic.lean`) it gives the quadratic form that the braiding
carries: Eilenberg and Mac Lane's trace map from abelian 3-cocycles to quadratic forms.

## References

* S. Eilenberg and S. Mac Lane, *Cohomology theory of abelian groups and homotopy theory* II,
  Proc. Natl. Acad. Sci. USA 36 (1950); the trace map.
* A. Joyal and R. Street, *Braided tensor categories*, Adv. Math. 102 (1993), §3.
-/

@[expose] public section

namespace TauTrack.Braiding

variable {K : Type*} [CommSemiring K] {M : Type*} [CommGroup M] {ω : Cocycle3 M K}

theorem AbelianCocycle.c_one_left (c : AbelianCocycle ω) (b : M) : c.c 1 b = 1 := by
  have h := c.hexagon_reverse 1 1 b
  simp only [ω.normalised, ω.one_mid_one, one_mul, mul_one, inv_one] at h
  have h' := congrArg Additive.ofMul h
  simp only [ofMul_mul] at h'
  exact Additive.ofMul.injective (by simpa using h')

/-- **The twist polarises to the monodromy**: `c(ab, ab) = c(a, a) c(b, b) · c(a, b) c(b, a)`,
whatever the associator. -/
theorem AbelianCocycle.self_mul (c : AbelianCocycle ω) (a b : M) :
    c.c (a * b) (a * b) = c.c a a * c.c b b * (c.c a b * c.c b a) := by
  have r := congrArg Additive.ofMul (c.hexagon_reverse a b (a * b))
  have f₁ := congrArg Additive.ofMul (c.hexagon_forward a a b)
  have f₂ := congrArg Additive.ofMul (c.hexagon_forward b a b)
  have co := congrArg Additive.ofMul (ω.cocycle a b a b)
  rw [mul_comm b a] at co
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv] at r f₁ f₂ co ⊢
  have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) r f₁) (congrArg₂ (· + ·) f₂ co)
  rw [← sub_eq_zero] at h ⊢
  convert h using 1
  abel

/-- **The monodromy** `c(a, b) c(b, a)` of an abelian 3-cocycle, as a bicharacter. -/
def AbelianCocycle.monodromy (c : AbelianCocycle ω) : M →* M →* Kˣ where
  toFun a :=
    { toFun b := c.c a b * c.c b a
      map_one' := by rw [c.c_one_right, c.c_one_left, mul_one]
      map_mul' b d := c.monodromy_mul_right a b d }
  map_one' := by
    ext b
    simp [c.c_one_right, c.c_one_left]
  map_mul' a b := by
    ext d
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.mul_apply]
    rw [mul_comm (c.c (a * b) d), c.monodromy_mul_right d a b, mul_comm (c.c d a),
      mul_comm (c.c d b)]

theorem AbelianCocycle.monodromy_apply (c : AbelianCocycle ω) (a b : M) :
    c.monodromy a b = c.c a b * c.c b a := rfl

/-- **The twist of an abelian 3-cocycle is a quadratic form** `θ(a) = c(a, a)` with polar the
monodromy. -/
def AbelianCocycle.quadForm (c : AbelianCocycle ω) : QuadForm M K where
  toFun a := c.c a a
  map_inv' a := by
    have h₁ := congrArg Additive.ofMul (c.self_mul a a⁻¹)
    have h₂ := congrArg Additive.ofMul (c.monodromy_mul_right a a a⁻¹)
    rw [mul_inv_cancel, c.c_one_right] at h₁
    rw [mul_inv_cancel, c.c_one_right, c.c_one_left] at h₂
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_one] at h₁ h₂
    have h := congrArg₂ (· - ·) h₁ h₂
    simp only [add_zero, sub_self] at h
    rw [← sub_eq_zero]
    convert h.symm using 1
    abel
  polar := c.monodromy
  polar_apply' a b := by
    rw [c.monodromy_apply, c.self_mul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel

theorem AbelianCocycle.quadForm_apply (c : AbelianCocycle ω) (a : M) : c.quadForm a = c.c a a :=
  rfl

theorem AbelianCocycle.quadForm_polar_apply (c : AbelianCocycle ω) (a b : M) :
    c.quadForm.polar a b = c.c a b * c.c b a := rfl

end TauTrack.Braiding
