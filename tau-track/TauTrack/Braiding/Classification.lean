module

public import TauTrack.Braiding.Quadratic

/-!
# Braidings of odd-order groups are classified by quadratic forms (S76)

The self-braiding `a ↦ R^{aa}` of R-symbols over the trivial associator is a quadratic form whose
polar is the double braiding (`quadForm`, `quadForm_polar_apply`). For a group of odd order every
quadratic form arises (`exists_quadForm_eq`), and two braidings are gauge equivalent exactly when
their quadratic forms agree (`gaugeEquiv_iff`): Joyal–Street's classification, at odd order and
over the trivial associator.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti

section Pointed

variable {K : Type*} [CommSemiring K] {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]

/-- The quadratic form of R-symbols over the trivial associator: the self-braiding
`a ↦ R^{aa}_{a²}`. -/
def quadForm (Q : RSymbols (FSymbols.ofMul K A)) : QuadForm A K := QuadForm.ofBichar (toBichar Q)

theorem quadForm_apply (Q : RSymbols (FSymbols.ofMul K A)) (a : A) : quadForm Q a = entry Q a a :=
  rfl

/-- The polar form of the self-braiding is the double braiding `R^{ba} R^{ab}`. -/
theorem quadForm_polar_apply (Q : RSymbols (FSymbols.ofMul K A)) (a b : A) :
    (quadForm Q).polar a b = entry Q a b * entry Q b a := rfl

/-- **Every quadratic form on a group of odd order is the self-braiding of a braiding of
`A`-graded modules with the standard associator.** -/
theorem exists_quadForm_eq {m : ℕ} (hm : Fintype.card A = 2 * m + 1) (q : QuadForm A K) :
    ∃ Q : RSymbols (FSymbols.ofMul K A), quadForm Q = q :=
  ⟨ofBichar K (q.halfPolar m), by rw [quadForm, toBichar_ofBichar, q.ofBichar_halfPolar hm]⟩

omit [DecidableEq A] in
/-- The entries of a bicharacter have order dividing `|A|`. -/
theorem bichar_pow_card (β : A →* A →* Kˣ) (a b : A) : β a b ^ Fintype.card A = 1 := by
  rw [← _root_.map_pow, pow_card_eq_one, MonoidHom.map_one]

/-- R-symbols over the trivial associator are **gauge equivalent by a bicharacter `u`** when
`R'^{ab} = u(b, a) R^{ab} u(a, b)⁻¹`. The identity functor with tensor structure
`u(a, b) : a ⊗ b → a ⊗ b` is then a braided monoidal equivalence: `u` is a 2-cocycle, so it
preserves the standard associator. -/
def GaugeEquiv (Q Q' : RSymbols (FSymbols.ofMul K A)) : Prop :=
  ∃ u : A →* A →* Kˣ, ∀ a b, entry Q' a b = entry Q a b * u b a * (u a b)⁻¹

/-- Gauge equivalent braidings have the same self-braiding. -/
theorem quadForm_eq_of_gaugeEquiv {Q Q' : RSymbols (FSymbols.ofMul K A)} (h : GaugeEquiv Q Q') :
    quadForm Q = quadForm Q' := by
  obtain ⟨u, hu⟩ := h
  ext a : 1
  rw [quadForm_apply, quadForm_apply, hu, mul_inv_cancel_right]

/-- **Joyal–Street for odd order, over the trivial associator.** On a group of odd order, two
braidings of `A`-graded modules with the standard associator are gauge equivalent exactly when
their self-braidings agree: the quadratic form is a complete invariant. -/
theorem gaugeEquiv_iff {m : ℕ} (hm : Fintype.card A = 2 * m + 1)
    (Q Q' : RSymbols (FSymbols.ofMul K A)) : GaugeEquiv Q Q' ↔ quadForm Q = quadForm Q' := by
  refine ⟨quadForm_eq_of_gaugeEquiv, fun h ↦ ?_⟩
  refine ⟨((toBichar Q' * (toBichar Q)⁻¹)⁻¹) ^ (m + 1), fun a b ↦ ?_⟩
  have hpol : entry Q' a b * entry Q' b a = entry Q a b * entry Q b a := by
    rw [← quadForm_polar_apply, ← quadForm_polar_apply, h]
  simp only [MonoidHom.pow_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, toBichar_apply]
  set x := entry Q a b
  set x' := entry Q' a b
  have hy : entry Q' b a * (entry Q b a)⁻¹ = (x' * x⁻¹)⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_inv_eq_iff_eq_mul, eq_comm]
    calc x * x'⁻¹ * entry Q b a = x'⁻¹ * (x * entry Q b a) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = entry Q' b a := by rw [← hpol, inv_mul_cancel_left]
  have h1 : x ^ Fintype.card A = 1 := bichar_pow_card (toBichar Q) a b
  have h1' : x' ^ Fintype.card A = 1 := bichar_pow_card (toBichar Q') a b
  have hn : (x' * x⁻¹) ^ (2 * m + 1) = 1 := by
    rw [mul_pow, inv_pow, ← hm, h1, h1', inv_one, one_mul]
  rw [hy, inv_inv, inv_pow, inv_inv, mul_assoc, ← pow_add,
    show m + 1 + (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, hn, one_mul, mul_comm x' x⁻¹,
    mul_inv_cancel_left]

end Pointed

end TauTrack.Braiding
