module

public import TauTrack.Braiding.Parity
public import Mathlib.Tactic.Abel

/-!
# Pointed braided categories from abelian 3-cocycles (S76)

A normalised 3-cocycle `ω` gives F-symbols for the group fusion rules (`ofCocycle`: the pentagon
is the cocycle identity, the triangle is normalisation). A function `c` satisfying the two hexagon
identities of an abelian 3-cocycle `(ω, c)` gives R-symbols (`ofAbelianCocycle`). For every such
pair the double braiding is a bicharacter (`AbelianCocycle.monodromy_mul_right`), and on an element
of order two the twist squared is the associator, `c(g, g)² = ω(g, g, g)`
(`AbelianCocycle.sq_self`); so a normalised coboundary allows no `√−1`
(`AbelianCocycle.self_ne_of_coboundary`).

## References

* S. Eilenberg, S. Mac Lane, abelian cohomology `H³_ab(A, M) ≅ Quad(A, M)` (1950s).
* A. Joyal, R. Street, *Braided tensor categories*, Adv. Math. 102 (1993), 20–78.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti

variable (K : Type*) [CommSemiring K] {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M]

/-- A normalised 3-cocycle on `M` with values in `Kˣ`. -/
structure Cocycle3 (M : Type*) [Monoid M] (K : Type*) [CommSemiring K] where
  /-- The values `ω(a, b, c)`. -/
  ω : M → M → M → Kˣ
  cocycle : ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d
  normalised : ∀ a c, ω a 1 c = 1

variable {K}

/-- The F-symbols of the group fusion rules with associator a 3-cocycle:
`F^{abc} = ω(a, b, c)`. -/
def ofCocycle (ω : Cocycle3 M K) : FSymbols K (FusionRules.ofMul M) where
  F a b c _ := Matrix.of fun _ _ ↦ (ω.ω a b c : K)
  Finv a b c _ := Matrix.of fun _ _ ↦ ((ω.ω a b c)⁻¹ : Kˣ)
  F_mul_Finv a b c d := by
    ext ⟨e, i, j⟩ y
    obtain rfl := FusionRules.mul_eq_of_ofMul i
    obtain rfl := FusionRules.mul_eq_of_ofMul j
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
      FusionRules.sum_sum_ofMul]
    simp [Matrix.one_apply, Subsingleton.elim _ y, mul_assoc]
  Finv_mul_F a b c d := by
    ext ⟨f, k, l⟩ y
    obtain rfl := FusionRules.mul_eq_of_ofMul k
    obtain rfl := FusionRules.mul_eq_of_ofMul l
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
      FusionRules.sum_sum_ofMul]
    simp [Matrix.one_apply, Subsingleton.elim _ y, mul_assoc]
  pentagon A B C D E p q r s i₁ i₂ i₃ k m n := by
    obtain rfl := FusionRules.mul_eq_of_ofMul i₁
    obtain rfl := FusionRules.mul_eq_of_ofMul i₂
    obtain rfl := FusionRules.mul_eq_of_ofMul i₃
    obtain rfl := FusionRules.mul_eq_of_ofMul k
    obtain rfl := FusionRules.mul_eq_of_ofMul m
    rw [FusionRules.sum_sum_ofMul]
    simp [FusionRules.ofMul_N, mul_assoc]
    have h := congrArg Units.val (ω.cocycle A B C D)
    simp only [Units.val_mul] at h
    rw [h, mul_assoc]
  triangle a c d j l := by
    simp [Subsingleton.elim j l, ω.normalised]

/-- R-symbols over the cocycle associator `ω`: a function `c` with the two hexagon identities of
an abelian 3-cocycle `(ω, c)` (Eilenberg–MacLane). -/
structure AbelianCocycle (ω : Cocycle3 M K) where
  /-- The braiding values `c(a, b)`. -/
  c : M → M → Kˣ
  hexagon_forward : ∀ a b d,
    ω.ω a b d * c a (b * d) * ω.ω b d a = c a b * ω.ω b a d * c a d
  hexagon_reverse : ∀ a b d,
    (ω.ω a b d)⁻¹ * c (a * b) d * (ω.ω d a b)⁻¹ = c b d * (ω.ω a d b)⁻¹ * c a d

/-- The R-symbols of an abelian 3-cocycle: `R^{ab} = c(a, b)`. -/
def ofAbelianCocycle {ω : Cocycle3 M K} (c : AbelianCocycle ω) : RSymbols (ofCocycle ω) where
  R a b _ := Matrix.of fun _ _ ↦ (c.c a b : K)
  Rinv a b _ := Matrix.of fun _ _ ↦ ((c.c a b)⁻¹ : Kˣ)
  R_mul_Rinv a b d := by
    ext i j
    obtain rfl := FusionRules.mul_eq_of_ofMul i
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, FusionRules.ofMul_N,
      mul_comm b a]
  Rinv_mul_R a b d := by
    ext i j
    obtain rfl := FusionRules.mul_eq_of_ofMul i
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, FusionRules.ofMul_N,
      mul_comm b a]
  hexagon_forward a b d x e g i j n o := by
    obtain rfl := FusionRules.mul_eq_of_ofMul i
    obtain rfl := FusionRules.mul_eq_of_ofMul j
    obtain rfl := FusionRules.mul_eq_of_ofMul n
    rw [FusionRules.sum_sum_ofMul]
    simp [FusionRules.ofMul_N, mul_comm, mul_left_comm, ofCocycle]
    have h := congrArg Units.val (c.hexagon_forward a b d)
    simp only [Units.val_mul] at h
    simp only [mul_comm, mul_left_comm] at h ⊢
    exact h
  hexagon_reverse a b d x f g k l n o := by
    obtain rfl := FusionRules.mul_eq_of_ofMul k
    obtain rfl := FusionRules.mul_eq_of_ofMul l
    obtain rfl := FusionRules.mul_eq_of_ofMul n
    rw [FusionRules.sum_sum_ofMul]
    simp [FusionRules.ofMul_N, mul_comm, mul_left_comm, ofCocycle]
    have h := congrArg Units.val (c.hexagon_reverse a b d)
    simp only [Units.val_mul] at h
    simp only [mul_comm, mul_left_comm] at h ⊢
    exact h

theorem ofAbelianCocycle_R {ω : Cocycle3 M K} (c : AbelianCocycle ω) {a b d : M}
    (i : Fin ((FusionRules.ofMul M).N a b d)) (j : Fin ((FusionRules.ofMul M).N b a d)) :
    (ofAbelianCocycle c).R a b d i j = c.c a b := rfl

theorem ofCocycle_F (ω : Cocycle3 M K) {a b c d : M} (x : (FusionRules.ofMul M).Left a b c d)
    (y : (FusionRules.ofMul M).Right a b c d) : (ofCocycle ω).F a b c d x y = ω.ω a b c := rfl

omit [Fintype M] [DecidableEq M] in
/-- **The double braiding of a pointed braided category is a bicharacter**, whatever the
associator: `c(a, bd) c(bd, a) = c(a, b) c(b, a) · c(a, d) c(d, a)`. The associator terms of the
forward hexagon at `(a, b, d)` cancel against those of the reverse hexagon at `(b, d, a)`. -/
theorem AbelianCocycle.monodromy_mul_right {ω : Cocycle3 M K} (c : AbelianCocycle ω) (a b d : M) :
    c.c a (b * d) * c.c (b * d) a = c.c a b * c.c b a * (c.c a d * c.c d a) := by
  have h₁ := congrArg Additive.ofMul (c.hexagon_forward a b d)
  have h₂ := congrArg Additive.ofMul (c.hexagon_reverse b d a)
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv] at h₁ h₂ ⊢
  have h := congrArg₂ (· + ·) h₁ h₂
  rw [← sub_eq_zero] at h ⊢
  convert h using 1
  abel

omit [Fintype M] [DecidableEq M] in
theorem Cocycle3.one_mid_one (ω : Cocycle3 M K) (a : M) : ω.ω 1 a 1 = 1 := by
  have h := ω.cocycle 1 1 a 1
  simp only [one_mul, mul_one, ω.normalised] at h
  exact left_eq_mul.mp h

omit [Fintype M] [DecidableEq M] in
theorem AbelianCocycle.c_one_right {ω : Cocycle3 M K} (c : AbelianCocycle ω) (a : M) :
    c.c a 1 = 1 := by
  have h := c.hexagon_forward a 1 1
  simp only [ω.normalised, ω.one_mid_one, one_mul, mul_one] at h
  exact left_eq_mul.mp h

omit [Fintype M] [DecidableEq M] in
/-- **The twist squared is the associator** on an element of order two:
`c(g, g)² = ω(g, g, g)` (the forward hexagon at `(g, g, g)`). -/
theorem AbelianCocycle.sq_self {ω : Cocycle3 M K} (c : AbelianCocycle ω) {g : M}
    (hg : g * g = 1) : c.c g g ^ 2 = ω.ω g g g := by
  have h := c.hexagon_forward g g g
  rw [hg, c.c_one_right, mul_one, mul_right_comm (c.c g g)] at h
  rw [sq]
  exact (mul_right_cancel h).symm

omit [Fintype M] [DecidableEq M] in
/-- A normalised coboundary `ω = δu` is trivial on `(g, g, g)` for `g² = 1`:
`δu(g, g, g) = u(g, g) u(g, 1) u(1, g)⁻¹ u(g, g)⁻¹ = 1`. -/
theorem Cocycle3.self_eq_one_of_coboundary (ω : Cocycle3 M K) (u : M → M → Kˣ)
    (hu : ∀ a, u a 1 = 1) (hu' : ∀ a, u 1 a = 1)
    (hω : ∀ a b c, ω.ω a b c = u b c * u a (b * c) * (u (a * b) c)⁻¹ * (u a b)⁻¹) {g : M}
    (hg : g * g = 1) : ω.ω g g g = 1 := by
  rw [hω, hg, hu, hu', inv_one, mul_one, mul_one, mul_inv_cancel]

omit [Fintype M] [DecidableEq M] in
/-- **The semion needs a nontrivial associator class.** If the associator is a normalised
coboundary and `2 ≠ 0`, an element of order two cannot braid with itself by a square root
of `-1`. -/
theorem AbelianCocycle.self_ne_of_coboundary {K : Type*} [CommRing K] (h2 : (2 : K) ≠ 0)
    {ω : Cocycle3 M K} (c : AbelianCocycle ω) (u : M → M → Kˣ) (hu : ∀ a, u a 1 = 1)
    (hu' : ∀ a, u 1 a = 1)
    (hω : ∀ a b c, ω.ω a b c = u b c * u a (b * c) * (u (a * b) c)⁻¹ * (u a b)⁻¹) {g : M}
    (hg : g * g = 1) {ι : K} (hι : ι ^ 2 = -1) : (c.c g g : K) ≠ ι := by
  intro h
  have h1 := congrArg Units.val (c.sq_self hg)
  rw [ω.self_eq_one_of_coboundary u hu hu' hω hg, Units.val_pow_eq_pow_val, h, hι,
    Units.val_one] at h1
  exact h2 (by rw [← sub_eq_zero.mpr h1.symm]; ring)

end TauTrack.Braiding
