module

public import TauTrack.Braiding.Bicharacter
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Quadratic forms of bicharacters; odd order (S76)

`QuadForm A K` is a quadratic form on a commutative group with values in `Kˣ`, written
multiplicatively. A bicharacter `β` has the quadratic form `a ↦ β(a, a)` with polar
`β(a, b) β(b, a)` (`QuadForm.ofBichar`). On a group of order `2m + 1` every quadratic form is of
this kind, through the symmetric bicharacter `polar^{m+1}` (`QuadForm.ofBichar_halfPolar`), which
is the only symmetric one (`QuadForm.halfPolar_ofBichar`). On an element of order two the diagonal
squares to one (`bichar_diag_sq`), and a bicharacter with trivial symmetrisation has a character
of order at most two on its diagonal (`diagHom_sq`): the parity.
-/

@[expose] public section

namespace TauTrack.Braiding

/-- A quadratic form on a commutative group `A` with values in the units of `K`, written
multiplicatively: `q(a⁻¹) = q(a)`, and the polar form `q(ab) q(a)⁻¹ q(b)⁻¹` is a bicharacter. -/
structure QuadForm (A : Type*) [CommGroup A] (K : Type*) [CommMonoid K] where
  /-- The values of the form. -/
  toFun : A → Kˣ
  map_inv' : ∀ a, toFun a⁻¹ = toFun a
  /-- The polar bicharacter. -/
  polar : A →* A →* Kˣ
  polar_apply' : ∀ a b, polar a b = toFun (a * b) * (toFun a)⁻¹ * (toFun b)⁻¹

namespace QuadForm

variable {A : Type*} [CommGroup A] {K : Type*} [CommMonoid K]

instance : CoeFun (QuadForm A K) (fun _ ↦ A → Kˣ) := ⟨toFun⟩

variable (q : QuadForm A K)

theorem map_inv (a : A) : q a⁻¹ = q a := q.map_inv' a

theorem polar_apply (a b : A) : q.polar a b = q (a * b) * (q a)⁻¹ * (q b)⁻¹ := q.polar_apply' a b

theorem map_mul (a b : A) : q (a * b) = q a * q b * q.polar a b := by
  rw [polar_apply]
  simp [mul_left_comm, mul_assoc]

theorem map_one : q 1 = 1 := by
  have h := q.polar_apply 1 1
  simp only [MonoidHom.map_one, mul_one, mul_inv_cancel, one_mul] at h
  exact inv_eq_one.mp h.symm

theorem polar_self (a : A) : q.polar a a = q a ^ 2 := by
  have h := q.polar_apply a a⁻¹
  rw [mul_inv_cancel, map_one, map_inv, MonoidHom.map_inv] at h
  rw [← inv_inj, h, one_mul, sq, mul_inv]

theorem map_pow (a : A) (n : ℕ) : q (a ^ n) = q a ^ (n ^ 2) := by
  induction n with
  | zero => simp [map_one]
  | succ n ih =>
    rw [pow_succ, map_mul, ih, _root_.map_pow q.polar, MonoidHom.pow_apply, polar_self,
      ← pow_mul, ← pow_succ, ← pow_add]
    ring_nf

theorem pow_card_eq_one [Fintype A] (h : Odd (Fintype.card A)) (a : A) :
    q a ^ Fintype.card A = 1 := by
  obtain ⟨m, hm⟩ := h
  set n := Fintype.card A
  have h1 : q a ^ (n ^ 2) = 1 := by rw [← map_pow, _root_.pow_card_eq_one, map_one]
  have h2 : q a ^ (2 * n) = 1 := by
    rw [pow_mul, ← polar_self, ← MonoidHom.pow_apply, ← _root_.map_pow, _root_.pow_card_eq_one,
      MonoidHom.map_one, MonoidHom.one_apply]
  have : n ^ 2 = n + 2 * n * m := by rw [hm]; ring
  rw [this, pow_add, pow_mul, h2, one_pow, mul_one] at h1
  exact h1

@[ext]
theorem ext {q q' : QuadForm A K} (h : ∀ a, q a = q' a) : q = q' := by
  obtain ⟨f, hf, p, hp⟩ := q
  obtain ⟨f', hf', p', hp'⟩ := q'
  obtain rfl : f = f' := funext h
  obtain rfl : p = p' := by
    ext a b : 2
    rw [hp, hp']
  rfl

/-- The quadratic form `a ↦ β(a, a)` of a bicharacter. Its polar form is the symmetrisation
`β(a, b) β(b, a)`. -/
def ofBichar (β : A →* A →* Kˣ) : QuadForm A K where
  toFun a := β a a
  map_inv' a := by simp
  polar := β * β.flip
  polar_apply' a b := by
    simp only [MonoidHom.mul_apply, MonoidHom.flip_apply, MonoidHom.map_mul]
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    simp only [mul_comm, mul_left_comm]

theorem ofBichar_apply (β : A →* A →* Kˣ) (a : A) : ofBichar β a = β a a := rfl

theorem ofBichar_polar_apply (β : A →* A →* Kˣ) (a b : A) :
    (ofBichar β).polar a b = β a b * β b a := rfl

/-- The bicharacter `(a, b) ↦ polar(a, b)^{m+1}`: on a group of order `2m + 1` it is the
symmetric bicharacter with diagonal `q`. -/
def halfPolar (m : ℕ) : A →* A →* Kˣ := (powMonoidHom (m + 1)).comp q.polar

theorem halfPolar_apply (m : ℕ) (a b : A) : q.halfPolar m a b = q.polar a b ^ (m + 1) := rfl

/-- **Every quadratic form on a group of odd order is the diagonal of a bicharacter**, namely of
`polar^{(n+1)/2}`: `polar(a, a)^{(n+1)/2} = q(a)^{n+1} = q(a)`, since `q(a)^n = 1`. -/
theorem ofBichar_halfPolar [Fintype A] {m : ℕ} (hm : Fintype.card A = 2 * m + 1) :
    ofBichar (q.halfPolar m) = q := by
  ext a : 1
  have h := q.pow_card_eq_one ⟨m, hm⟩ a
  rw [ofBichar_apply, halfPolar_apply, polar_self, ← pow_mul, hm] at *
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, h, one_mul]

/-- On a group of order `2m + 1`, a symmetric bicharacter is determined by its diagonal: it is
`polar^{m+1}`. -/
theorem halfPolar_ofBichar [Fintype A] {m : ℕ} (hm : Fintype.card A = 2 * m + 1)
    (β : A →* A →* Kˣ) (hβ : ∀ a b, β a b = β b a) : (ofBichar β).halfPolar m = β := by
  ext a b : 2
  have hn : β a b ^ (2 * m + 1) = 1 := by
    rw [← hm, ← _root_.map_pow, _root_.pow_card_eq_one, MonoidHom.map_one]
  rw [halfPolar_apply, ofBichar_polar_apply, hβ b a, ← sq, ← pow_mul,
    show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, hn, one_mul]

end QuadForm

section Diagonal

variable {M : Type*} [CommMonoid M] {K : Type*} [CommMonoid K]

/-- On an element of order two, the diagonal of a bicharacter squares to one:
`β(g, g)² = β(g, g²) = 1`. -/
theorem bichar_diag_sq {β : M →* M →* Kˣ} {g : M} (hg : g * g = 1) : β g g ^ 2 = 1 := by
  rw [sq, ← MonoidHom.map_mul, hg, MonoidHom.map_one]

/-- The diagonal of a bicharacter whose double braiding is trivial, `β(a, b) β(b, a) = 1`, is a
character. -/
def diagHom (β : M →* M →* Kˣ) (hβ : ∀ a b, β a b * β b a = 1) : M →* Kˣ where
  toFun a := β a a
  map_one' := by simp
  map_mul' a b := by
    simp only [MonoidHom.map_mul, MonoidHom.mul_apply]
    calc _ = β a a * β b b * (β a b * β b a) := by
          simp only [mul_comm, mul_left_comm]
      _ = β a a * β b b := by rw [hβ, mul_one]

theorem diagHom_apply (β : M →* M →* Kˣ) (hβ : ∀ a b, β a b * β b a = 1) (a : M) :
    diagHom β hβ a = β a a := rfl

/-- **The parity of a symmetric braiding.** For a symmetric braiding over the trivial associator
the self-braiding `a ↦ R^{aa}` is a character of order at most two. -/
theorem diagHom_sq (β : M →* M →* Kˣ) (hβ : ∀ a b, β a b * β b a = 1) (a : M) :
    diagHom β hβ a ^ 2 = 1 := by
  rw [sq]
  exact hβ a a

end Diagonal

end TauTrack.Braiding
