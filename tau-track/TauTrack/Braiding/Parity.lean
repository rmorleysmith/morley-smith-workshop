module

public import TauTrack.Braiding.Classification
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# The parity: super vector spaces, and the semion obstruction (S76)

`parity K` is the bicharacter `(-1)^{ab}` on `ℤ/2`; its R-symbols `superVec K` are the braiding of
super vector spaces. It is symmetric, and its self-braiding is the character `(-1)^F`
(`diagHom_parity`). Over the trivial associator an element of order two braids with itself by a
square root of `1` (`R_sq_eq_one`), never by a square root of `-1` when `2 ≠ 0`
(`R_ne_of_sq_eq_neg_one`).
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti

/-- The homomorphism `ℤ/2 → G` sending the generator to an element `x` with `x² = 1`. -/
def sqOneHom {G : Type*} [Monoid G] (x : G) (hx : x ^ 2 = 1) : Multiplicative (ZMod 2) →* G where
  toFun a := x ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

theorem sqOneHom_apply {G : Type*} [Monoid G] (x : G) (hx : x ^ 2 = 1)
    (a : Multiplicative (ZMod 2)) :
    sqOneHom x hx a = x ^ (Multiplicative.toAdd a).val := rfl

variable (K : Type*) [CommRing K]

/-- **The parity bicharacter** `β(a, b) = (-1)^{ab}` on `ℤ/2`. -/
def parity : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* Kˣ :=
  sqOneHom (sqOneHom (-1 : Kˣ) (by simp)) (by
    refine MonoidHom.ext fun a ↦ ?_
    simp only [MonoidHom.pow_apply, sqOneHom_apply, MonoidHom.one_apply]
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow])

theorem parity_apply (a b : Multiplicative (ZMod 2)) :
    parity K a b = (-1) ^ ((Multiplicative.toAdd a).val * (Multiplicative.toAdd b).val) := by
  simp [parity, sqOneHom_apply, MonoidHom.pow_apply, ← pow_mul, mul_comm]

/-- The parity bicharacter is symmetric. -/
theorem parity_comm (a b : Multiplicative (ZMod 2)) : parity K a b = parity K b a := by
  rw [parity_apply, parity_apply, mul_comm]

/-- The generator `g` of `ℤ/2` braids with itself by `-1`. -/
theorem parity_self_gen :
    parity K (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = -1 := by
  rw [parity_apply,
    show (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val = 1 from rfl, one_mul,
    pow_one]

/-- **Super vector spaces.** The braiding of `ℤ/2`-graded modules with the standard associator
and the Koszul sign `R^{ab} = (-1)^{ab}`. -/
def superVec : RSymbols (FSymbols.ofMul K (Multiplicative (ZMod 2))) := ofBichar K (parity K)

theorem superVec_entry (a b : Multiplicative (ZMod 2)) : entry (superVec K) a b = parity K a b :=
  rfl

theorem parity_mul_parity (a b : Multiplicative (ZMod 2)) : parity K a b * parity K b a = 1 := by
  rw [parity_comm K b a, parity_apply, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The braiding of super vector spaces is symmetric: the double braiding is trivial. -/
theorem superVec_symmetric (a b : Multiplicative (ZMod 2)) :
    entry (superVec K) a b * entry (superVec K) b a = 1 :=
  parity_mul_parity K a b

/-- The self-braiding of super vector spaces is the parity character `(-1)^F`. -/
theorem diagHom_parity :
    diagHom (parity K) (parity_mul_parity K) = sqOneHom (-1 : Kˣ) (by simp) := by
  refine MonoidHom.ext fun a ↦ ?_
  rw [diagHom_apply, parity_apply, sqOneHom_apply]
  have hv := ZMod.val_lt (Multiplicative.toAdd a)
  rcases (by omega : (Multiplicative.toAdd a).val = 0 ∨ (Multiplicative.toAdd a).val = 1)
    with h | h <;> simp [h]

section Obstruction

variable {K} {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M]

/-- Over the standard associator, an element of order two braids with itself by a square root
of `1`. -/
theorem R_sq_eq_one (Q : RSymbols (FSymbols.ofMul K M)) {g c : M} (hg : g * g = 1)
    (i : Fin ((FusionRules.ofMul M).N g g c)) (j : Fin ((FusionRules.ofMul M).N g g c)) :
    Q.R g g c i j ^ 2 = 1 := by
  rw [R_eq_entry, ← toBichar_apply, ← Units.val_pow_eq_pow_val, bichar_diag_sq hg, Units.val_one]

/-- **The semion needs an associator.** If `2 ≠ 0` in `K`, no braiding of `M`-graded modules
with the standard associator braids an element of order two with itself by a square root of
`-1`. -/
theorem R_ne_of_sq_eq_neg_one (h2 : (2 : K) ≠ 0) (Q : RSymbols (FSymbols.ofMul K M)) {g c : M}
    (hg : g * g = 1) (i : Fin ((FusionRules.ofMul M).N g g c))
    (j : Fin ((FusionRules.ofMul M).N g g c)) {ι : K} (hι : ι ^ 2 = -1) : Q.R g g c i j ≠ ι := by
  intro h
  have h1 := R_sq_eq_one Q hg i j
  rw [h, hι] at h1
  exact h2 (by rw [← sub_eq_zero.mpr h1.symm]; ring)

end Obstruction

end TauTrack.Braiding
