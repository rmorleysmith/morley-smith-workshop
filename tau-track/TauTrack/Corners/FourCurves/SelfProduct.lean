import TauTrack.Corners.FourCurves.ShiodaMitani

/-!
# Self-products carry the square of the form

Let `τ` be a root of `aτ² + Bτ + aC = 0`, a form `f = (a, B, aC)` with `gcd(a, B) = 1`. Then
`f` is united with itself, and its Dirichlet composition with itself is `h = (a², B, C)` (Cox,
*Primes of the form x² + ny²*, Lemma 3.2; TauCeti's `picClass_mul_picClass_of_united` identifies the
class of `h` with the square of the class of `f`). This file shows that the transcendental lattice of
`E_τ × E_τ` is `2h`.

* `mem_trSelf_united`: **`T(E_τ × E_τ)` has `ℤ`-basis `v2 = a e₁₄ − a e₂₃ − B e₃₄`,
  `v1 = e₁₂ − C e₃₄`**;
* `gram_trSelf_united`: **its Gram matrix is `[[2a², B], [B, 2C]] = 2(a², B, C)`**, twice the
  composition `f ∘ f`;
* `selfProduct`: the statement for `E_τ × E_τ`, through the Hodge classes.

For `a = 1` this is `PrincipalCM.lean` (`f ∘ f = f` is principal); at `D = −20` the form
`(3, 4, 3)` (equivalent to `[2, 2, 3]`) gives `2(9, 4, 1) ~ 2(1, 0, 5)` (`gram_trSelf_twenty'`), the
principal form, against `T = 2Q` for `E_τ × E_{3τ+4}` (Shioda–Mitani). In every case `E_τ × E_τ`
carries `Q²`, and `E_τ × E_{aτ+b}` carries `Q`.
-/

namespace TauTrack.Corners.FourCurves

open TauTrack.S42 TauTrack.S43 TauTrack.S51 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Sum Complex

variable {a B C : ℤ} {τ : ℂ}

/-- `v1 = e₁₂ − C e₃₄`. -/
def v1 (C : ℤ) : L6 := Sum.elim ![1, 0, 0] ![-C, 0, 0]

/-- `v2 = a e₁₄ − a e₂₃ − B e₃₄`. -/
def v2 (a B : ℤ) : L6 := Sum.elim ![0, 0, a] ![-B, 0, -a]

theorem v1_mem (ha : a ≠ 0) : v1 C ∈ trSelf a B (a * C) := by
  intro x ⟨g1, g2⟩
  have hx : x (inr 0) = C * x (inl 0) := by
    apply mul_left_cancel₀ ha
    linear_combination g1
  rw [inter_apply]
  simp [v1, hx]
  ring

theorem v2_mem : v2 a B ∈ trSelf a B (a * C) := by
  intro x ⟨g1, g2⟩
  rw [inter_apply]
  simp [v2]
  linear_combination -g2

/-- **`v2, v1` is a `ℤ`-basis of `T(E_τ × E_τ)` for `f = (a, B, aC)` with `gcd(a, B) = 1`.** -/
theorem mem_trSelf_united (ha : a ≠ 0) (hcop : IsCoprime a B) (y : L6) :
    y ∈ trSelf a B (a * C) ↔ ∃ m n : ℤ, y = m • v2 a B + n • v1 C := by
  constructor
  · intro h
    have e1 := h (Sum.elim ![0, 1, 0] ![0, 0, 0]) (by rw [mem_nsSelf]; simp)
    have e2 := h (Sum.elim ![0, 0, 0] ![0, 1, 0]) (by rw [mem_nsSelf]; simp)
    have e3 := h (Sum.elim ![0, 0, 1] ![0, 0, 1]) (by rw [mem_nsSelf]; simp)
    have e4 := h (Sum.elim ![a, 0, 0] ![a * C, 0, B]) (by rw [mem_nsSelf]; constructor <;> simp <;> ring)
    simp [inter_apply] at e1 e2 e3 e4
    have hdvd : a ∣ B * y (inl 2) := ⟨-(y (inr 0)) - C * y (inl 0), by linear_combination -e4⟩
    obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have h34 : y (inr 0) = -(C * y (inl 0)) - B * t := by
      apply mul_left_cancel₀ ha
      rw [ht] at e4
      linear_combination -e4
    refine ⟨t, y (inl 0), ?_⟩
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [v1, v2, e1, e2, ht, h34]
    · ring
    · ring
    · linear_combination -e3 - ht
  · rintro ⟨m, n, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ v2_mem) (Submodule.smul_mem _ _ (v1_mem ha))

/-- **The Gram matrix: `2(a², B, C)`, twice the Dirichlet composition of `(a, B, aC)` with
itself.** -/
theorem gram_trSelf_united : gram ![v2 a B, v1 C] = !![2 * a ^ 2, B; B, 2 * C] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, inter_apply, v1, v2] <;> ring

/-- **The self-product.** For `τ` non-real with `aτ² + Bτ + aC = 0`, `a ≠ 0`, `gcd(a, B) = 1`,
the transcendental lattice of `E_τ × E_τ` (the orthogonal complement of its Hodge classes) has
`ℤ`-basis `v2, v1` with Gram matrix `2(a², B, C)`. -/
theorem selfProduct (ha : a ≠ 0) (hcop : IsCoprime a B) (hτ : τ.im ≠ 0)
    (h : a * τ ^ 2 + B * τ + (a * C : ℤ) = 0) :
    (∀ y, (∀ x ∈ hodgeClasses (hodgeProd τ τ hτ hτ) 1, inter x y = 0) ↔
      ∃ m n : ℤ, y = m • v2 a B + n • v1 C) ∧
      gram ![v2 a B, v1 C] = !![2 * a ^ 2, B; B, 2 * C] := by
  refine ⟨fun y ↦ ?_, gram_trSelf_united⟩
  rw [← mem_trSelf_united ha hcop y]
  simp only [mem_hodgeClasses_self ha hτ h]
  rfl

/-- `D = −20` with `f = (3, 4, 3)`: the self-product has `T = 2(9, 4, 1)`, and `v1`, `v2 − 2 v1`
have Gram `[[2, 0], [0, 10]]`: `(9, 4, 1) ~ (1, 0, 5)`, the principal form. -/
theorem gram_trSelf_twenty' : gram ![v1 1, v2 3 4 - 2 • v1 1] = !![2, 0; 0, 10] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, inter_apply, v1, v2]

end TauTrack.Corners.FourCurves
