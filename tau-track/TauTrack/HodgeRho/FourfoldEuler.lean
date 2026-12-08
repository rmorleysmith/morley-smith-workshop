import TauTrack.HodgeRho.AlphaBetaLocal
import TauTrack.HodgeRho.FourfoldTate
import TauTrack.S62.TatePole
import TauTrack.Zeta12.H2FunRho

/-!
# `Λ⁴` of the Künneth factors: the Euler factors of `L(H⁴(E_i² × E_ρ²), s)`

For an abelian variety `A`, `H⁴(A) = Λ⁴H¹(A)`. For `A = E_i² × E_ρ²` (`E_i = 32a2`,
`E_ρ = 27a3`) the eigenvalues of `Frob_p` on `H¹(A)` are `u, ū, u, ū, v, v̄, v, v̄` with
`u + ū = a_p(E_i)`, `uū = p`, `v + v̄ = a_p(E_ρ)`, `vv̄ = p`. This file proves that round 7's
product `LH4Fourfold` (FourfoldTate) has these Euler factors at every prime `p ≥ 5`.

## Main results

* `lambdaFour_eq_kunnethH4`: in any commutative ring, `∏_{|S| = 4} (1 − (∏_{j ∈ S} λ_j) X)` over
  the `70` four-element subsets equals the Künneth polynomial `kunnethH4 a b p`:
  `(1 − p²X)¹⁸` times the factors of `{u², ū²} ⊗ {v², v̄²}`, of `{u², ū²}` and `{v², v̄²}`
  (four times each, twisted by `p`) and of `H¹(E_i) ⊗ H¹(E_ρ)` (eight times, twisted by `p`).
  The `70` subsets fall into `19` types (`image_fourType`, `card_2200`, …, by `decide +kernel`).
* `kunnethH4_eq_h4Factors`: the Künneth polynomial is round 7's product in all four splitting
  types of `p` in `ℚ(ζ₁₂)`; at an inert prime the two `Sym²`-factors regroup with the twisted
  ones (`tensorF_regroup`, `tensorF_regroup'`).
* `lambdaFour_eq_h4PS`, `h4PS_eq`: at every prime `p ≥ 5` the factors are the Euler factors of
  `ζ(s − 2)¹¹ L(χ₋₃, s − 2)³ L(χ₋₄, s − 2)³ L(χ₁₂, s − 2) L(f₁₆, s − 1)² L(f₂₇, s − 1)²`,
  `L_K(α², s − 1) L_K(β², s − 1) L_K(Ψ, s − 1)⁸ L_K(Ψ², s)` with `K = ℚ(ζ₁₂)`,
  `f₁₆ = η(4z)⁶`, `f₂₇ = η(3z)²η(9z)²Θ_{A₂}(3z)`.
* `localIdentityPsiSq`, `normCoeff_psiSq_series`: **Artin formalism for `Ψ²`**,
  `L_K(Ψ², s) = L(f₁₆ ⊗ f₂₇, s)` at every `p ≥ 5`: the ideal sums of `Ψ²` over `K` have the
  Rankin–Selberg Euler factor `psiSqPS p` of the two CM forms.
* `heckeAlpha_L_eq`, `heckeBeta_L_eq`: **Artin formalism analytically** on `Re s > 2`,
  `L_K(α², s) = L(f₁₆, s) L(f₁₆ ⊗ χ₋₃, s)` and `L_K(β², s) = L(f₂₇, s) L(f₂₇ ⊗ χ₋₄, s)`, from
  AlphaBetaLocal's identities of arithmetic functions.
* `bell_h4AF_mul_lambdaFour`: **as formal Dirichlet series**, the Bell series at `p ≥ 5` of the
  convolution `h4AF` of the ten coefficient sequences is `det(1 − X Frob_p | Λ⁴H¹(A))⁻¹`.
* `hasSum_h4AF`, `LH4Fourfold_eulerFactor`: **analytically**, on `Re s > 3` round 7's continued
  product `LH4Fourfold s` is the absolutely convergent Dirichlet series `Σ h4AF(n) n^{−s}`, so
  its Euler factor at every `p ≥ 5` is `det(1 − p^{−s} Frob_p | H⁴(A))⁻¹`.

The primes `2` and `3` are not compared with `Λ⁴` here; there `h4AF` carries round 7's factors.

## Classical sources

* A. Weil, *Variétés abéliennes et courbes algébriques* (1948): `H^•(A) = Λ^•H¹(A)`, Künneth.
* E. Hecke (1918, 1920): Größencharaktere; M. Deuring (1953–1957): `L(E, s)` of a CM curve is a
  Hecke `L`-function.
* E. Artin (1923, 1931): `L`-functions of induced representations.
* R. A. Rankin (1939), A. Selberg (1940): `L(f ⊗ g, s)`.
* E. T. Bell (1915): Bell series of multiplicative functions.
* J. Tate (1965): the pole order of `L(H^{2k}, s)` at `s = k + 1` is the rank of the Tate classes.
-/

open PowerSeries

namespace TauTrack.HodgeRho.FourfoldEuler

/-! ### Euler factors of traces and determinants -/

section Algebra

variable {R : Type*} [CommRing R]

/-- `1 − c·X`. -/
def lin (c X : R) : R := 1 - c * X

/-- `1 − A·Y + D·Y²`, the Euler factor of trace `A` and determinant `D`. -/
def quadF (A D Y : R) : R := 1 - A * Y + D * Y ^ 2

/-- `det(1 − X·(F₁ ⊗ F₂))` for `F₁, F₂` of traces `A₁, A₂` and determinants `D₁, D₂`. -/
def tensorF (A₁ D₁ A₂ D₂ X : R) : R :=
  1 - A₁ * A₂ * X + (A₁ ^ 2 * D₂ + A₂ ^ 2 * D₁ - 2 * D₁ * D₂) * X ^ 2 -
    A₁ * A₂ * D₁ * D₂ * X ^ 3 + D₁ ^ 2 * D₂ ^ 2 * X ^ 4

theorem quadF_split {x₁ x₂ A D : R} (hA : x₁ + x₂ = A) (hD : x₁ * x₂ = D) (Y : R) :
    quadF A D Y = lin x₁ Y * lin x₂ Y := by
  subst hA hD
  unfold quadF lin
  ring

theorem tensorF_split {x₁ x₂ y₁ y₂ A₁ D₁ A₂ D₂ : R} (h₁ : x₁ + x₂ = A₁) (h₂ : x₁ * x₂ = D₁)
    (h₃ : y₁ + y₂ = A₂) (h₄ : y₁ * y₂ = D₂) (X : R) :
    tensorF A₁ D₁ A₂ D₂ X =
      lin (x₁ * y₁) X * lin (x₁ * y₂) X * lin (x₂ * y₁) X * lin (x₂ * y₂) X := by
  subst h₁ h₂ h₃ h₄
  unfold tensorF lin
  ring

theorem lin_mul (c P X : R) : lin c (P * X) = lin (c * P) X := by
  unfold lin
  ring

/-! ### `Λ⁴` of the eight eigenvalues -/

/-- The eight Frobenius eigenvalues on `H¹(E_i² × E_ρ²)`: `u, ū` on each copy of `H¹(E_i)`,
`v, v̄` on each copy of `H¹(E_ρ)`. -/
def eig8 (u u' v v' : R) : Fin 8 → R := ![u, u', u, u', v, v', v, v']

/-- **`det(1 − X·Frob | Λ⁴H¹)`**: the product over the `70` four-element subsets of the eight
eigenlines. -/
def lambdaFour (u u' v v' X : R) : R :=
  ∏ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4, (1 - (∏ j ∈ S, eig8 u u' v v' j) * X)

/-- The class of an eigenline: `0, 1` for `u, ū`, and `2, 3` for `v, v̄`. -/
def cls (j : Fin 8) : Fin 4 := ⟨j.val % 2 + 2 * (j.val / 4), by omega⟩

omit [CommRing R] in
theorem eig8_eq (u u' v v' : R) (j : Fin 8) : eig8 u u' v v' j = ![u, u', v, v'] (cls j) := by
  fin_cases j <;> rfl

/-- The type of a subset: how many of `u, ū, v, v̄` it picks. -/
def fourType (S : Finset (Fin 8)) : ℕ × ℕ × ℕ × ℕ :=
  ((S.filter (cls · = 0)).card, (S.filter (cls · = 1)).card, (S.filter (cls · = 2)).card,
    (S.filter (cls · = 3)).card)

theorem prod_eig8 (u u' v v' : R) (S : Finset (Fin 8)) :
    ∏ j ∈ S, eig8 u u' v v' j = u ^ (fourType S).1 * u' ^ (fourType S).2.1 *
      v ^ (fourType S).2.2.1 * v' ^ (fourType S).2.2.2 := by
  rw [← Finset.prod_fiberwise S cls, Fin.prod_univ_four]
  have h : ∀ k : Fin 4, ∏ j ∈ S with cls j = k, eig8 u u' v v' j =
      ![u, u', v, v'] k ^ (S.filter (cls · = k)).card := fun k ↦ by
    rw [Finset.prod_congr rfl (g := fun _ ↦ ![u, u', v, v'] k) fun j hj ↦ by
      rw [eig8_eq, (Finset.mem_filter.1 hj).2], Finset.prod_const]
  rw [h 0, h 1, h 2, h 3]
  rfl

/-- The factor of the type `(i, j, k, l)`: `1 − uⁱ ū^j v^k v̄^l X`. -/
def typeFactor (u u' v v' X : R) (t : ℕ × ℕ × ℕ × ℕ) : R :=
  1 - u ^ t.1 * u' ^ t.2.1 * v ^ t.2.2.1 * v' ^ t.2.2.2 * X

local notation "𝒫₄" => Finset.powersetCard 4 (Finset.univ : Finset (Fin 8))

theorem lambdaFour_eq_types (u u' v v' X : R) :
    lambdaFour u u' v v' X =
      ∏ t ∈ Finset.image fourType 𝒫₄,
        typeFactor u u' v v' X t ^ (Finset.filter (fourType · = t) 𝒫₄).card := by
  rw [lambdaFour, ← Finset.prod_comp (typeFactor u u' v v' X) fourType]
  exact Finset.prod_congr rfl fun S _ ↦ by rw [typeFactor, prod_eig8]

end Algebra

/-! ### The nineteen types and their multiplicities -/

local notation "𝒫₄" => Finset.powersetCard 4 (Finset.univ : Finset (Fin 8))

theorem image_fourType : Finset.image fourType 𝒫₄ =
    {(2, 2, 0, 0), (0, 0, 2, 2), (1, 1, 1, 1), (2, 0, 2, 0), (2, 0, 0, 2), (0, 2, 2, 0),
      (0, 2, 0, 2), (2, 0, 1, 1), (0, 2, 1, 1), (1, 1, 2, 0), (1, 1, 0, 2), (1, 0, 2, 1),
      (2, 1, 1, 0), (1, 0, 1, 2), (2, 1, 0, 1), (0, 1, 2, 1), (1, 2, 1, 0), (0, 1, 1, 2),
      (1, 2, 0, 1)} := by
  decide +kernel


theorem card_2200 : (Finset.filter (fourType · = (2, 2, 0, 0)) 𝒫₄).card = 1 := by
  decide +kernel

theorem card_0022 : (Finset.filter (fourType · = (0, 0, 2, 2)) 𝒫₄).card = 1 := by
  decide +kernel

theorem card_1111 : (Finset.filter (fourType · = (1, 1, 1, 1)) 𝒫₄).card = 16 := by
  decide +kernel

theorem card_2020 : (Finset.filter (fourType · = (2, 0, 2, 0)) 𝒫₄).card = 1 := by
  decide +kernel

theorem card_2002 : (Finset.filter (fourType · = (2, 0, 0, 2)) 𝒫₄).card = 1 := by
  decide +kernel

theorem card_0220 : (Finset.filter (fourType · = (0, 2, 2, 0)) 𝒫₄).card = 1 := by
  decide +kernel

theorem card_0202 : (Finset.filter (fourType · = (0, 2, 0, 2)) 𝒫₄).card = 1 := by
  decide +kernel

theorem card_2011 : (Finset.filter (fourType · = (2, 0, 1, 1)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_0211 : (Finset.filter (fourType · = (0, 2, 1, 1)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_1120 : (Finset.filter (fourType · = (1, 1, 2, 0)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_1102 : (Finset.filter (fourType · = (1, 1, 0, 2)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_1021 : (Finset.filter (fourType · = (1, 0, 2, 1)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_2110 : (Finset.filter (fourType · = (2, 1, 1, 0)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_1012 : (Finset.filter (fourType · = (1, 0, 1, 2)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_2101 : (Finset.filter (fourType · = (2, 1, 0, 1)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_0121 : (Finset.filter (fourType · = (0, 1, 2, 1)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_1210 : (Finset.filter (fourType · = (1, 2, 1, 0)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_0112 : (Finset.filter (fourType · = (0, 1, 1, 2)) 𝒫₄).card = 4 := by
  decide +kernel

theorem card_1201 : (Finset.filter (fourType · = (1, 2, 0, 1)) 𝒫₄).card = 4 := by
  decide +kernel

/-! ### The Künneth polynomial of `H⁴` -/

section Kunneth

variable {R : Type*} [CommRing R]

/-- **The Künneth polynomial of `H⁴(E_i² × E_ρ²)`** in the traces `a`, `b` of Frobenius on
`H¹(E_i)`, `H¹(E_ρ)` and the weight `P = p`. -/
def kunnethH4 (a b P X : R) : R :=
  lin (P ^ 2) X ^ 18 * tensorF (a ^ 2 - 2 * P) (P ^ 2) (b ^ 2 - 2 * P) (P ^ 2) X *
    quadF (a ^ 2 - 2 * P) (P ^ 2) (P * X) ^ 4 * quadF (b ^ 2 - 2 * P) (P ^ 2) (P * X) ^ 4 *
    tensorF a P b P (P * X) ^ 8

/-- **`Λ⁴` of the Künneth factors**: with `u + ū = a`, `uū = p`, `v + v̄ = b`, `vv̄ = p`, the
product over the `70` four-element subsets is the Künneth polynomial `kunnethH4 a b p`. -/
theorem lambdaFour_eq_kunnethH4 {u u' v v' P : R} (hu : u * u' = P) (hv : v * v' = P) (X : R) :
    lambdaFour u u' v v' X = kunnethH4 (u + u') (v + v') P X := by
  rw [lambdaFour_eq_types, image_fourType]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton, card_2200, card_0022, card_1111, card_2020, card_2002, card_0220,
    card_0202, card_2011, card_0211, card_1120, card_1102, card_1021, card_2110, card_1012,
    card_2101, card_0121, card_1210, card_0112, card_1201]
  have e2200 : typeFactor u u' v v' X (2, 2, 0, 0) = lin (P ^ 2) X := by
    simp only [typeFactor, lin]
    linear_combination (-(u * u' + P) * X) * hu
  have e0022 : typeFactor u u' v v' X (0, 0, 2, 2) = lin (P ^ 2) X := by
    simp only [typeFactor, lin]
    linear_combination (-(v * v' + P) * X) * hv
  have e1111 : typeFactor u u' v v' X (1, 1, 1, 1) = lin (P ^ 2) X := by
    simp only [typeFactor, lin]
    linear_combination (-(v * v') * X) * hu + (-P * X) * hv
  have e2020 : typeFactor u u' v v' X (2, 0, 2, 0) = lin (u ^ 2 * v ^ 2) X := by
    simp only [typeFactor, lin]
    linear_combination
  have e2002 : typeFactor u u' v v' X (2, 0, 0, 2) = lin (u ^ 2 * v' ^ 2) X := by
    simp only [typeFactor, lin]
    linear_combination
  have e0220 : typeFactor u u' v v' X (0, 2, 2, 0) = lin (u' ^ 2 * v ^ 2) X := by
    simp only [typeFactor, lin]
    linear_combination
  have e0202 : typeFactor u u' v v' X (0, 2, 0, 2) = lin (u' ^ 2 * v' ^ 2) X := by
    simp only [typeFactor, lin]
    linear_combination
  have e2011 : typeFactor u u' v v' X (2, 0, 1, 1) = lin (u ^ 2 * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u ^ 2 * X) * hv
  have e0211 : typeFactor u u' v v' X (0, 2, 1, 1) = lin (u' ^ 2 * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u' ^ 2 * X) * hv
  have e1120 : typeFactor u u' v v' X (1, 1, 2, 0) = lin (v ^ 2 * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-v ^ 2 * X) * hu
  have e1102 : typeFactor u u' v v' X (1, 1, 0, 2) = lin (v' ^ 2 * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-v' ^ 2 * X) * hu
  have e1021 : typeFactor u u' v v' X (1, 0, 2, 1) = lin (u * v * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u * v * X) * hv
  have e2110 : typeFactor u u' v v' X (2, 1, 1, 0) = lin (u * v * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u * v * X) * hu
  have e1012 : typeFactor u u' v v' X (1, 0, 1, 2) = lin (u * v' * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u * v' * X) * hv
  have e2101 : typeFactor u u' v v' X (2, 1, 0, 1) = lin (u * v' * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u * v' * X) * hu
  have e0121 : typeFactor u u' v v' X (0, 1, 2, 1) = lin (u' * v * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u' * v * X) * hv
  have e1210 : typeFactor u u' v v' X (1, 2, 1, 0) = lin (u' * v * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u' * v * X) * hu
  have e0112 : typeFactor u u' v v' X (0, 1, 1, 2) = lin (u' * v' * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u' * v' * X) * hv
  have e1201 : typeFactor u u' v v' X (1, 2, 0, 1) = lin (u' * v' * P) X := by
    simp only [typeFactor, lin]
    linear_combination (-u' * v' * X) * hu
  have t1 : tensorF ((u + u') ^ 2 - 2 * P) (P ^ 2) ((v + v') ^ 2 - 2 * P) (P ^ 2) X =
      lin (u ^ 2 * v ^ 2) X * lin (u ^ 2 * v' ^ 2) X * lin (u' ^ 2 * v ^ 2) X *
        lin (u' ^ 2 * v' ^ 2) X :=
    tensorF_split (by rw [← hu]; ring) (by rw [← hu]; ring) (by rw [← hv]; ring)
      (by rw [← hv]; ring) X
  have q1 : quadF ((u + u') ^ 2 - 2 * P) (P ^ 2) (P * X) = lin (u ^ 2 * P) X * lin (u' ^ 2 * P) X
      := by
    rw [quadF_split (x₁ := u ^ 2) (x₂ := u' ^ 2) (by rw [← hu]; ring) (by rw [← hu]; ring),
      lin_mul, lin_mul]
  have q2 : quadF ((v + v') ^ 2 - 2 * P) (P ^ 2) (P * X) = lin (v ^ 2 * P) X * lin (v' ^ 2 * P) X
      := by
    rw [quadF_split (x₁ := v ^ 2) (x₂ := v' ^ 2) (by rw [← hv]; ring) (by rw [← hv]; ring),
      lin_mul, lin_mul]
  have m : tensorF (u + u') P (v + v') P (P * X) =
      lin (u * v * P) X * lin (u * v' * P) X * lin (u' * v * P) X * lin (u' * v' * P) X := by
    rw [tensorF_split (x₁ := u) (x₂ := u') (y₁ := v) (y₂ := v') rfl hu rfl hv, lin_mul, lin_mul,
      lin_mul, lin_mul]
  rw [e2200, e0022, e1111, e2020, e2002, e0220, e0202, e2011, e0211, e1120, e1102, e1021, e2110,
    e1012, e2101, e0121, e1210, e0112, e1201, kunnethH4, t1, q1, q2, m]
  ring

end Kunneth

/-! ### The factorisation of round 7 -/

section Factors

variable {R : Type*} [CommRing R]

/-- **The product of round 7, at a good prime**, as a polynomial in `X = p^{−s}`, with
`P = p`, `a = a_p(E_i)`, `b = a_p(E_ρ)`, `c₁₆ = c_p(f₁₆)`, `c₂₇ = c_p(f₂₇)`, `e₃ = χ₋₃(p)`,
`e₄ = χ₋₄(p)`: the Euler factor of
`ζ(s−2)¹¹ L(χ₋₃, s−2)³ L(χ₋₄, s−2)³ L(χ₁₂, s−2) L(f₁₆, s−1)² L(f₂₇, s−1)²
L(f₁₆, s−1) L(f₁₆ ⊗ χ₋₃, s−1) L(f₂₇, s−1) L(f₂₇ ⊗ χ₋₄, s−1) L(H¹ ⊗ H¹, s−1)⁸ L(f₁₆ ⊗ f₂₇, s)`. -/
def h4Factors (a b P c16 c27 e3 e4 X : R) : R :=
  lin (P ^ 2) X ^ 11 * lin (e3 * P ^ 2) X ^ 3 * lin (e4 * P ^ 2) X ^ 3 * lin (e3 * e4 * P ^ 2) X *
    quadF c16 (e4 * P ^ 2) (P * X) ^ 2 * quadF c27 (e3 * P ^ 2) (P * X) ^ 2 *
    (quadF c16 (e4 * P ^ 2) (P * X) * quadF (e3 * c16) (e4 * e3 ^ 2 * P ^ 2) (P * X)) *
    (quadF c27 (e3 * P ^ 2) (P * X) * quadF (e4 * c27) (e3 * e4 ^ 2 * P ^ 2) (P * X)) *
    tensorF a P b P (P * X) ^ 8 * tensorF c16 (e4 * P ^ 2) c27 (e3 * P ^ 2) X

theorem quadF_neg_two (P X : R) : quadF (-(2 * P)) (P ^ 2) (P * X) = lin (-P ^ 2) X ^ 2 := by
  unfold quadF lin
  ring

theorem quadF_zero_neg (P X : R) : quadF 0 (-P ^ 2) (P * X) = lin (P ^ 2) X * lin (-P ^ 2) X := by
  unfold quadF lin
  ring

/-- **Regrouping at an inert prime of `ℚ(ρ)`**: the eigenvalues `−p, −p` of `Frob_p` on the
`Sym²`-part of `H²(E_ρ × E_ρ)`, against the `f₂₇`-factor `1 − p²X²` and its `χ₋₄`-twist. -/
theorem tensorF_regroup (A P X : R) :
    tensorF A (P ^ 2) (-(2 * P)) (P ^ 2) X * quadF A (P ^ 2) (P * X) =
      quadF (-A) (P ^ 2) (P * X) * tensorF A (P ^ 2) 0 (-P ^ 2) X := by
  unfold tensorF quadF
  ring

/-- **Regrouping at an inert prime of `ℚ(i)`**. -/
theorem tensorF_regroup' (B P X : R) :
    tensorF (-(2 * P)) (P ^ 2) B (P ^ 2) X * quadF B (P ^ 2) (P * X) =
      quadF (-B) (P ^ 2) (P * X) * tensorF 0 (-P ^ 2) B (P ^ 2) X := by
  unfold tensorF quadF
  ring

theorem tensorF_neg_two (P X : R) :
    tensorF (-(2 * P)) (P ^ 2) (-(2 * P)) (P ^ 2) X = lin (P ^ 2) X ^ 4 := by
  unfold tensorF lin
  ring

theorem tensorF_zero_zero (P X : R) :
    tensorF 0 (-P ^ 2) 0 (-P ^ 2) X = lin (P ^ 2) X ^ 2 * lin (-P ^ 2) X ^ 2 := by
  unfold tensorF lin
  ring

theorem kunnethH4_eq_h4Factors {a b P c16 c27 e3 e4 : R} (he4 : e4 = 1 ∨ e4 = -1 ∧ a = 0)
    (he3 : e3 = 1 ∨ e3 = -1 ∧ b = 0) (hc16 : c16 = a ^ 2 - P - e4 * P)
    (hc27 : c27 = b ^ 2 - P - e3 * P) (X : R) :
    kunnethH4 a b P X = h4Factors a b P c16 c27 e3 e4 X := by
  rcases he4 with rfl | ⟨rfl, rfl⟩ <;> rcases he3 with rfl | ⟨rfl, rfl⟩
  · obtain rfl : c16 = a ^ 2 - 2 * P := by rw [hc16]; ring
    obtain rfl : c27 = b ^ 2 - 2 * P := by rw [hc27]; ring
    rw [kunnethH4, h4Factors]
    simp only [one_mul, mul_one, one_pow]
    ring
  · obtain rfl : c16 = a ^ 2 - 2 * P := by rw [hc16]; ring
    obtain rfl : c27 = 0 := by rw [hc27]; ring
    rw [kunnethH4, h4Factors]
    simp only [one_mul, mul_one, one_pow, neg_one_mul, neg_one_sq, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    rw [quadF_neg_two, quadF_zero_neg]
    linear_combination (lin (P ^ 2) X ^ 18 * lin (-P ^ 2) X ^ 8 *
      quadF (a ^ 2 - 2 * P) (P ^ 2) (P * X) ^ 3 * tensorF a P 0 P (P * X) ^ 8) *
      tensorF_regroup (a ^ 2 - 2 * P) P X
  · obtain rfl : c16 = 0 := by rw [hc16]; ring
    obtain rfl : c27 = b ^ 2 - 2 * P := by rw [hc27]; ring
    rw [kunnethH4, h4Factors]
    simp only [one_mul, mul_one, one_pow, neg_one_mul, neg_one_sq, mul_neg, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    rw [quadF_neg_two, quadF_zero_neg]
    linear_combination (lin (P ^ 2) X ^ 18 * lin (-P ^ 2) X ^ 8 *
      quadF (b ^ 2 - 2 * P) (P ^ 2) (P * X) ^ 3 * tensorF 0 P b P (P * X) ^ 8) *
      tensorF_regroup' (b ^ 2 - 2 * P) P X
  · obtain rfl : c16 = 0 := by rw [hc16]; ring
    obtain rfl : c27 = 0 := by rw [hc27]; ring
    rw [kunnethH4, h4Factors]
    simp only [one_mul, mul_one, neg_one_mul, neg_one_sq, mul_neg, neg_neg, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    rw [quadF_neg_two, quadF_zero_neg, tensorF_neg_two, tensorF_zero_zero]
    ring

end Factors

/-! ### At a good prime -/

section Primes

open NumberField Ideal TauTrack TauTrack.S54 TauTrack.S56 TauTrack.S69 TauTrack.S69.CycloTwelve
  TauTrack.S69.HeckeSplit TauTrack.S69.PsiIdeal TauTrack.S69.PsiPrimes TauTrack.HodgeRho.PsiCross

variable {p : ℕ} [hp : Fact p.Prime]

theorem map_lin {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (c X : S) :
    φ (lin c X) = lin (φ c) (φ X) := by
  simp only [lin, map_sub, map_one, map_mul]

theorem map_quadF {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (A D Y : S) :
    φ (quadF A D Y) = quadF (φ A) (φ D) (φ Y) := by
  simp only [quadF, map_sub, map_add, map_one, map_mul, map_pow]

theorem map_tensorF {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (A₁ D₁ A₂ D₂ X : S) :
    φ (tensorF A₁ D₁ A₂ D₂ X) = tensorF (φ A₁) (φ D₁) (φ A₂) (φ D₂) (φ X) := by
  simp only [tensorF, map_sub, map_add, map_one, map_mul, map_pow, map_ofNat]

theorem mixedS_eq_tensorF {S : Type*} [CommRing S] (A B P X : S) :
    mixedS A B P X = tensorF A P B P X := by
  unfold mixedS tensorF
  ring

/-- **The data at `i`**: `χ₋₄(p) = 1`, or `χ₋₄(p) = −1` and `a_p(E_i) = 0`; and
`c_p(f₁₆) = a_p(E_i)² − p − χ₋₄(p)p` (S54's `trace_H2_eq_eta`). -/
theorem data_i (h5 : 5 ≤ p) :
    (chiFour (p : ZMod 4) = 1 ∨
        chiFour (p : ZMod 4) = -1 ∧ ((curve32 (ZMod p)).frobeniusTrace : ℂ) = 0) ∧
      ((coeff p eta16Series : ℤ) : ℂ) =
        ((curve32 (ZMod p)).frobeniusTrace : ℂ) ^ 2 - p - chiFour (p : ZMod 4) * p := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
  · rw [chiFour_of_mod_four_eq_one h, coeff_eta16Series_split h]
    exact ⟨Or.inl rfl, by ring⟩
  · rw [chiFour_of_mod_four_eq_three h, coeff_eta16Series_of_mod_four (by omega),
      trace32_eq_zero h]
    exact ⟨Or.inr ⟨rfl, by simp⟩, by push_cast; ring⟩

/-- **The data at `ρ`**: `χ₋₃(p) = 1`, or `χ₋₃(p) = −1` and `a_p(E_ρ) = 0`; and
`c_p(f₂₇) = a_p(E_ρ)² − p − χ₋₃(p)p` (S54's `trace_H2_curve27`). -/
theorem data_rho (h5 : 5 ≤ p) :
    (chiThree (p : ZMod 3) = 1 ∨
        chiThree (p : ZMod 3) = -1 ∧ ((curve27 (ZMod p)).frobeniusTrace : ℂ) = 0) ∧
      ((coeff p eta27HexSeries : ℤ) : ℂ) =
        ((curve27 (ZMod p)).frobeniusTrace : ℂ) ^ 2 - p - chiThree (p : ZMod 3) * p := by
  have h3 : p % 3 ≠ 0 := RankinHecke.three_ne_of_five_le hp.out h5
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
  · rw [chiThree_of_mod_three_eq_one h, coeff_eta27HexSeries_split h]
    exact ⟨Or.inl rfl, by ring⟩
  · rw [chiThree_of_mod_three_eq_two h, coeff_eta27HexSeries_of_mod_three (by omega),
      trace27_eq_zero h]
    exact ⟨Or.inr ⟨rfl, by simp⟩, by push_cast; ring⟩

/-- **The Euler factor of round 7's product at `p`**, in `ℂ⟦X⟧`, `X = p^{−s}`. -/
noncomputable def h4PS (p : ℕ) [Fact p.Prime] : PowerSeries ℂ :=
  h4Factors (C ((curve32 (ZMod p)).frobeniusTrace : ℂ)) (C ((curve27 (ZMod p)).frobeniusTrace : ℂ))
    (C (p : ℂ)) (C ((coeff p eta16Series : ℤ) : ℂ)) (C ((coeff p eta27HexSeries : ℤ) : ℂ))
    (C (chiThree (p : ZMod 3))) (C (chiFour (p : ZMod 4))) X

/-- **`Λ⁴` of the Künneth factors at every prime `p ≥ 5`**: for Frobenius eigenvalues
`u + ū = a_p(E_i)`, `uū = p`, `v + v̄ = a_p(E_ρ)`, `vv̄ = p`, the product over the `70`
four-element subsets of `{u, ū, u, ū, v, v̄, v, v̄}` is the Euler factor of round 7's product. -/
theorem lambdaFour_eq_h4PS (h5 : 5 ≤ p) {u u' v v' : ℂ}
    (hu : u + u' = (curve32 (ZMod p)).frobeniusTrace) (hu' : u * u' = p)
    (hv : v + v' = (curve27 (ZMod p)).frobeniusTrace) (hv' : v * v' = p) :
    lambdaFour (C u) (C u') (C v) (C v') (X : PowerSeries ℂ) = h4PS p := by
  obtain ⟨he4, hc16⟩ := data_i h5
  obtain ⟨he3, hc27⟩ := data_rho h5
  rw [lambdaFour_eq_kunnethH4 (P := C (p : ℂ)) (by rw [← map_mul, hu'])
    (by rw [← map_mul, hv']), ← map_add, ← map_add, hu, hv, h4PS]
  apply kunnethH4_eq_h4Factors
  · rcases he4 with h | ⟨h, ha⟩
    · exact Or.inl (by rw [h, map_one])
    · exact Or.inr ⟨by rw [h, map_neg, map_one], by rw [ha, map_zero]⟩
  · rcases he3 with h | ⟨h, hb⟩
    · exact Or.inl (by rw [h, map_one])
    · exact Or.inr ⟨by rw [h, map_neg, map_one], by rw [hb, map_zero]⟩
  · rw [hc16]
    simp only [map_sub, map_mul, map_pow]
  · rw [hc27]
    simp only [map_sub, map_mul, map_pow]

/-! ### The named Euler factors -/

/-- `L_p(f₁₆ ⊗ f₂₇)`, Rankin's tensor product, as a power series in `X = p^{−s}`, inverted:
`det(1 − X·(Frob | f₁₆) ⊗ (Frob | f₂₇))`. Over `K` it is `L_K(Ψ²)` (`localIdentityPsiSq`). -/
noncomputable def psiSqPS (p : ℕ) : PowerSeries ℂ :=
  tensorF (C ((coeff p eta16Series : ℤ) : ℂ)) (C (chiFour (p : ZMod 4) * (p : ℂ) ^ 2))
    (C ((coeff p eta27HexSeries : ℤ) : ℂ)) (C (chiThree (p : ZMod 3) * (p : ℂ) ^ 2)) X

theorem rescale_heckePoly_eq (a c d : ℂ) :
    rescale a (heckePoly c d) = quadF (C c) (C d) (C a * X) := by
  simp only [heckePoly, quadF, map_sub, map_add, map_mul, map_one, map_pow, rescale_X,
    rescale_C_eq]

omit hp in
theorem rescale_alphaPS (a : ℂ) : rescale a (alphaPS p) =
    quadF (C ((coeff p eta16Series : ℤ) : ℂ)) (C (chiFour (p : ZMod 4) * (p : ℂ) ^ 2)) (C a * X) *
      quadF (C (chiThree (p : ZMod 3) * ((coeff p eta16Series : ℤ) : ℂ)))
        (C (chiFour (p : ZMod 4) * chiThree (p : ZMod 3) ^ 2 * (p : ℂ) ^ 2)) (C a * X) := by
  rw [show alphaPS p = heckePoly ((coeff p eta16Series : ℤ) : ℂ)
      (chiFour (p : ZMod 4) * (p : ℂ) ^ 2) *
      heckePoly (chiThree (p : ZMod 3) * ((coeff p eta16Series : ℤ) : ℂ))
        (chiFour (p : ZMod 4) * chiThree (p : ZMod 3) ^ 2 * (p : ℂ) ^ 2) from rfl,
    map_mul, rescale_heckePoly_eq, rescale_heckePoly_eq]

omit hp in
theorem rescale_betaPS (a : ℂ) : rescale a (betaPS p) =
    quadF (C ((coeff p eta27HexSeries : ℤ) : ℂ)) (C (chiThree (p : ZMod 3) * (p : ℂ) ^ 2))
        (C a * X) *
      quadF (C (chiFour (p : ZMod 4) * ((coeff p eta27HexSeries : ℤ) : ℂ)))
        (C (chiThree (p : ZMod 3) * chiFour (p : ZMod 4) ^ 2 * (p : ℂ) ^ 2)) (C a * X) := by
  rw [show betaPS p = heckePoly ((coeff p eta27HexSeries : ℤ) : ℂ)
      (chiThree (p : ZMod 3) * (p : ℂ) ^ 2) *
      heckePoly (chiFour (p : ZMod 4) * ((coeff p eta27HexSeries : ℤ) : ℂ))
        (chiThree (p : ZMod 3) * chiFour (p : ZMod 4) ^ 2 * (p : ℂ) ^ 2) from rfl,
    map_mul, rescale_heckePoly_eq, rescale_heckePoly_eq]

theorem rescale_crossPS (a : ℂ) : rescale a (crossPS p) =
    tensorF (C ((curve32 (ZMod p)).frobeniusTrace : ℂ)) (C (p : ℂ))
      (C ((curve27 (ZMod p)).frobeniusTrace : ℂ)) (C (p : ℂ)) (C a * X) := by
  rw [crossPS_eq, mixedS_eq_tensorF, map_tensorF, rescale_X, rescale_C_eq, rescale_C_eq,
    rescale_C_eq]

theorem coprime_twelve (h5 : 5 ≤ p) : p.Coprime 12 := by
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := RankinHecke.three_ne_of_five_le hp.out h5
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  rcases (by omega : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) with h | h | h | h <;>
    rw [h] <;> rfl

/-- **Round 7's product at `p ≥ 5`, factor by factor**: `h4PS p` is
`(1 − p²X)¹¹ (1 − χ₋₃(p)p²X)³ (1 − χ₋₄(p)p²X)³ (1 − χ₁₂(p)p²X)` times the factors of
`L(f₁₆, s−1)²`, `L(f₂₇, s−1)²`, `L_K(α², s−1)` (`alphaPS`), `L_K(β², s−1)` (`betaPS`),
`L(H¹ ⊗ H¹, s−1)⁸ = L_K(Ψ, s−1)⁸` (`crossPS`) and `L(f₁₆ ⊗ f₂₇, s) = L_K(Ψ², s)` (`psiSqPS`);
the shift `s ↦ s − 1` is `X ↦ pX` (`rescale p`). -/
theorem h4PS_eq (h5 : 5 ≤ p) : h4PS p =
    (1 - C ((p : ℂ) ^ 2) * X) ^ 11 * (1 - C (chiThree (p : ZMod 3) * (p : ℂ) ^ 2) * X) ^ 3 *
      (1 - C (chiFour (p : ZMod 4) * (p : ℂ) ^ 2) * X) ^ 3 *
      (1 - C (chiTwelve (p : ZMod 12) * (p : ℂ) ^ 2) * X) *
      rescale (p : ℂ) (heckePoly ((coeff p eta16Series : ℤ) : ℂ)
        (chiFour (p : ZMod 4) * (p : ℂ) ^ 2)) ^ 2 *
      rescale (p : ℂ) (heckePoly ((coeff p eta27HexSeries : ℤ) : ℂ)
        (chiThree (p : ZMod 3) * (p : ℂ) ^ 2)) ^ 2 *
      rescale (p : ℂ) (alphaPS p) * rescale (p : ℂ) (betaPS p) * rescale (p : ℂ) (crossPS p) ^ 8 *
      psiSqPS p := by
  rw [chiTwelve_of_coprime (coprime_twelve h5), rescale_heckePoly_eq, rescale_heckePoly_eq,
    rescale_alphaPS, rescale_betaPS, rescale_crossPS, psiSqPS, h4PS, h4Factors]
  simp only [lin, map_mul, map_pow]
  ring

/-! ### `L_K(Ψ²) = L(f₁₆ ⊗ f₂₇)` at every `p ≥ 5` -/

theorem tensorF_C_eq {x₁ x₂ y₁ y₂ A₁ D₁ A₂ D₂ : ℂ} (h₁ : x₁ + x₂ = A₁) (h₂ : x₁ * x₂ = D₁)
    (h₃ : y₁ + y₂ = A₂) (h₄ : y₁ * y₂ = D₂) :
    tensorF (C A₁) (C D₁) (C A₂) (C D₂) (X : PowerSeries ℂ) =
      (1 - C (x₁ * y₁) * X) * (1 - C (x₁ * y₂) * X) * (1 - C (x₂ * y₁) * X) *
        (1 - C (x₂ * y₂) * X) := by
  rw [tensorF_split (x₁ := C x₁) (x₂ := C x₂) (y₁ := C y₁) (y₂ := C y₂)
    (by rw [← map_add, h₁]) (by rw [← map_mul, h₂]) (by rw [← map_add, h₃])
    (by rw [← map_mul, h₄])]
  simp only [lin, map_mul]

/-- **`L_K(Ψ²) = L(f₁₆ ⊗ f₂₇)` at `p ≥ 5`**: `∏_{𝔓 ∣ p} (1 − Ψ(𝔓)² X^f) = psiSqPS p`. The
values: `(x_i y_j)²` on four primes of degree `1` at `p ≡ 1 (12)`; `p²x₁⁴, p²x₂⁴` on two primes of
degree `2` at `p ≡ 5`; `p²y₁⁴, p²y₂⁴` at `p ≡ 7`; `p⁴, p⁴` at `p ≡ 11`. -/
theorem localIdentityPsiSq (h5 : 5 ≤ p) :
    LocalIdentityW (fun I ↦ psiCHom I ^ 2) (psiSqPS p) p := by
  obtain ⟨c, hpc, hN⟩ := exists_prime_coord h5
  have v1 := psiCHom_span_coord c
  have v5 : psiCHom (span {coord (gal5 c)}) =
      chiI (toGI (normI c)) * chiR (star (toZw (normRho c))) := by
    rw [psiCHom_span_coord, normI_gal5, normRho_gal5, toZw_conjRho]
  have v7 : psiCHom (span {coord (gal7 c)}) =
      chiI (star (toGI (normI c))) * chiR (toZw (normRho c)) := by
    rw [psiCHom_span_coord, normI_gal7, toGI_star, normRho_gal7]
  have v11 : psiCHom (span {coord (gal11 c)}) =
      chiI (star (toGI (normI c))) * chiR (star (toZw (normRho c))) := by
    rw [psiCHom_span_coord, normI_gal11, toGI_star, normRho_gal11, toZw_conjRho]
  have ha : toGI (normI c) * star (toGI (normI c)) = (p : GaussianInt) ^ orderOf (p : ZMod 12) := by
    rw [toGI_mul_star, hN]; push_cast; ring
  have hb : toZw (normRho c) * star (toZw (normRho c)) = (p : Zω) ^ orderOf (p : ZMod 12) := by
    rw [toZw_mul_star, hN]; push_cast; ring
  have hcc : coord c ∈ span {coord c} := mem_span_singleton_self _
  have := isPrime_span_coord h5 hN
  by_cases h1 : p % 12 = 1
  · rw [orderOf_one_mod h1, pow_one] at ha hb
    obtain ⟨hs, hP⟩ := gauss_splitC (by omega) ha
    obtain ⟨hσ, hQ⟩ := eis_splitC (by omega) hb
    refine localW_one h5 h1 hN _ _ ?_
    rw [psiSqPS, tensorF_C_eq (x₁ := chiI (toGI (normI c)) ^ 2)
      (x₂ := chiI (star (toGI (normI c))) ^ 2) (y₁ := chiR (toZw (normRho c)) ^ 2)
      (y₂ := chiR (star (toZw (normRho c))) ^ 2) ?_ ?_ ?_ ?_]
    · rw [v1, v5, v7, v11]
      simp only [pow_one, mul_pow]
    · rw [coeff_eta16Series_split (by omega), hs, hP]; ring
    · rw [chiFour_of_mod_four_eq_one (by omega), hP]; ring
    · rw [coeff_eta27HexSeries_split (by omega), hσ, hQ]; ring
    · rw [chiThree_of_mod_three_eq_one (by omega), hQ]; ring
  rw [orderOf_ne_one_mod h5 h1] at ha hb
  rcases mod_twelve_cases h5 h1 with hq | hq | hq
  · have hG := eis_inertC (by omega) hb
    obtain ⟨x₁, x₂, hs, hP, hx₁, hx₂⟩ :=
      gauss_split_sqC (by omega) ha (not_assoc_I h5 _ hpc hcc (frob_mem5 hq _ hpc hcc))
    refine localW_five h5 hq hpc hN _ _ ?_
    rw [v1, v7, hx₁, hx₂, hG, psiSqPS, coeff_eta16Series_split (by omega),
      coeff_eta27HexSeries_of_mod_three (by omega), hs, chiFour_of_mod_four_eq_one (by omega),
      chiThree_of_mod_three_eq_two (by omega), hP]
    simp only [tensorF, map_sub, map_add, map_mul, map_pow, map_one, map_neg, map_zero,
      map_ofNat, Int.cast_zero]
    ring
  · have hF := gauss_inertC (by omega) ha
    obtain ⟨u₁, u₂, hσ, hQ, hu₁, hu₂⟩ :=
      eis_split_sqC (by omega) hb (not_assoc_R h5 _ hpc hcc (frob_mem7 hq _ hpc hcc))
    refine localW_seven h5 hq hpc hN _ _ ?_
    rw [v1, v5, hu₁, hu₂, hF, psiSqPS, coeff_eta16Series_of_mod_four (by omega),
      coeff_eta27HexSeries_split (by omega), hσ, chiFour_of_mod_four_eq_three (by omega),
      chiThree_of_mod_three_eq_one (by omega), hQ]
    simp only [tensorF, map_sub, map_add, map_mul, map_pow, map_one, map_neg, map_zero,
      map_ofNat, Int.cast_zero]
    ring
  · have hF := gauss_inertC (by omega) ha
    have hG := eis_inertC (by omega) hb
    have hG' := eis_inertC (p := p) (by omega) (b := star (toZw (normRho c)))
      (by rw [star_star, mul_comm]; exact hb)
    refine localW_eleven h5 hq hpc hN _ _ ?_
    rw [v1, v5, hF, hG, hG', psiSqPS, coeff_eta16Series_of_mod_four (by omega),
      coeff_eta27HexSeries_of_mod_three (by omega), chiFour_of_mod_four_eq_three (by omega),
      chiThree_of_mod_three_eq_two (by omega)]
    simp only [tensorF, map_mul, map_pow, map_one, map_neg, map_zero, Int.cast_zero]
    ring

/-- **The `Ψ²` ideal sums at `p ≥ 5`**: `Σ_k (Σ_{N𝔞 = p^k} Ψ(𝔞)²) X^k = 1/psiSqPS p`. -/
theorem normCoeff_psiSq_series (h5 : 5 ≤ p) :
    mk (fun k ↦ TauCeti.normCoeff Kz (psiRaw ^ 2).toIdealArithmeticFunction (p ^ k)) *
      psiSqPS p = 1 := by
  refine normCoeff_series_of_local (psiRaw ^ 2) ?_
  have e : (⇑(psiRaw ^ 2) : Ideal (𝓞 Kz) → ℂ) = fun I ↦ psiCHom I ^ 2 := funext fun I ↦ by
    rw [TauCeti.MultiplicativeIdealWeight.pow_apply _ two_ne_zero, psiRaw_apply]
  rw [e]
  exact localIdentityPsiSq h5

/-! ### The formal Dirichlet series -/

section Dirichlet

open ArithmeticFunction TauCeti

/-- `n ↦ nᵏ f(n)`, the coefficients of `L(f, s − k)`. -/
noncomputable def shiftAF (k : ℕ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ((pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℂ).pmul f

theorem bell_shiftAF (k : ℕ) (f : ArithmeticFunction ℂ) :
    TauTrack.bell p (shiftAF k f) = rescale ((p : ℂ) ^ k) (TauTrack.bell p f) := by
  ext m
  rw [TauTrack.coeff_bell, coeff_rescale, TauTrack.coeff_bell, shiftAF, pmul_apply, natCoe_apply,
    pow_apply, ite_eq_right fun h ↦ pow_ne_zero m hp.out.ne_zero h.2]
  push_cast
  ring

/-- **The coefficients of round 7's product**:
`ζ(s−2)¹¹ L(χ₋₃, s−2)³ L(χ₋₄, s−2)³ L(χ₁₂, s−2) L(f₁₆, s−1)² L(f₂₇, s−1)² L_K(α², s−1)
L_K(β², s−1) L_K(Ψ, s−1)⁸ L_K(Ψ², s)` as a Dirichlet convolution. -/
noncomputable def h4AF : ArithmeticFunction ℂ :=
  shiftAF 2 ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) ^ 11 *
    shiftAF 2 (charAF chiThree) ^ 3 * shiftAF 2 (charAF chiFour) ^ 3 *
    shiftAF 2 (charAF chiTwelve) *
    shiftAF 1 f16AF ^ 2 * shiftAF 1 f27AF ^ 2 *
    shiftAF 1 (normCoeff Kz alphaRaw.toIdealArithmeticFunction) *
    shiftAF 1 (normCoeff Kz betaRaw.toIdealArithmeticFunction) *
    shiftAF 1 (normCoeff Kz psiRaw.toIdealArithmeticFunction) ^ 8 *
    normCoeff Kz (psiRaw ^ 2).toIdealArithmeticFunction

theorem bell_pair_mul {f g : ArithmeticFunction ℂ} {F G : PowerSeries ℂ}
    (h₁ : TauTrack.bell p f * F = 1) (h₂ : TauTrack.bell p g * G = 1) :
    TauTrack.bell p (f * g) * (F * G) = 1 := by
  rw [TauTrack.bell_mul hp.out]
  linear_combination (TauTrack.bell p g * G) * h₁ + h₂

theorem bell_pair_pow {f : ArithmeticFunction ℂ} {F : PowerSeries ℂ}
    (h : TauTrack.bell p f * F = 1) (n : ℕ) : TauTrack.bell p (f ^ n) * F ^ n = 1 := by
  rw [show TauTrack.bell p (f ^ n) = TauTrack.bellHom hp.out (f ^ n) from rfl, map_pow,
    ← mul_pow]
  exact (congrArg (· ^ n) h).trans (one_pow n)

theorem bell_shift_zeta :
    TauTrack.bell p (shiftAF 2 ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) *
      (1 - C ((p : ℂ) ^ 2) * X) = 1 := by
  rw [bell_shiftAF, TauTrack.bell_zeta hp.out,
    show (1 - C ((p : ℂ) ^ 2) * X : PowerSeries ℂ) = rescale ((p : ℂ) ^ 2) (1 - C 1 * X) by
      simp only [map_sub, map_one, rescale_X, one_mul],
    ← map_mul, TauTrack.geomSeries_mul, map_one]

theorem bell_shift_char {N : ℕ} (χ : DirichletCharacter ℂ N) :
    TauTrack.bell p (shiftAF 2 (charAF χ)) * (1 - C (χ p * (p : ℂ) ^ 2) * X) = 1 := by
  rw [bell_shiftAF, TauTrack.bell_charAF χ hp.out,
    show (1 - C (χ p * (p : ℂ) ^ 2) * X : PowerSeries ℂ) =
      rescale ((p : ℂ) ^ 2) (1 - C (χ p) * X) by
      simp only [map_sub, map_one, map_mul, rescale_X, rescale_C_eq]
      ring,
    ← map_mul, TauTrack.geomSeries_mul, map_one]

theorem bell_shift_one {f : ArithmeticFunction ℂ} {T : PowerSeries ℂ}
    (h : TauTrack.bell p f * T = 1) : TauTrack.bell p (shiftAF 1 f) * rescale (p : ℂ) T = 1 := by
  rw [bell_shiftAF, pow_one, ← map_mul, h, map_one]

/-- **The Bell series of round 7's product at `p ≥ 5`** inverts `h4PS p`. -/
theorem bell_h4AF_mul (h5 : 5 ≤ p) : TauTrack.bell p h4AF * h4PS p = 1 := by
  rw [h4AF, h4PS_eq h5]
  refine bell_pair_mul (bell_pair_mul (bell_pair_mul (bell_pair_mul (bell_pair_mul
    (bell_pair_mul (bell_pair_mul (bell_pair_mul (bell_pair_mul
      (bell_pair_pow bell_shift_zeta 11) (bell_pair_pow (bell_shift_char chiThree) 3))
      (bell_pair_pow (bell_shift_char chiFour) 3)) (bell_shift_char chiTwelve))
      (bell_pair_pow (bell_shift_one bell_f16AF) 2)) (bell_pair_pow (bell_shift_one bell_f27AF) 2))
      (bell_shift_one (normCoeff_alpha_series h5))) (bell_shift_one (normCoeff_beta_series h5)))
      (bell_pair_pow (bell_shift_one (normCoeff_series h5)) 8)) (normCoeff_psiSq_series h5)

/-- **The `L`-series of `H⁴(E_i² × E_ρ²)` is round 7's product, as formal Dirichlet series, at
every prime `p ≥ 5`**: the Bell series of the coefficients `h4AF` of the product inverts
`det(1 − X·Frob_p | Λ⁴H¹)`, the product over the `70` four-element subsets of the eigenvalues
`u, ū, u, ū, v, v̄, v, v̄` of `Frob_p` on `H¹(E_i) ⊕ H¹(E_i) ⊕ H¹(E_ρ) ⊕ H¹(E_ρ)`. -/
theorem bell_h4AF_mul_lambdaFour (h5 : 5 ≤ p) {u u' v v' : ℂ}
    (hu : u + u' = (curve32 (ZMod p)).frobeniusTrace) (hu' : u * u' = p)
    (hv : v + v' = (curve27 (ZMod p)).frobeniusTrace) (hv' : v * v' = p) :
    TauTrack.bell p h4AF * lambdaFour (C u) (C u') (C v) (C v') X = 1 := by
  rw [lambdaFour_eq_h4PS h5 hu hu' hv hv']
  exact bell_h4AF_mul h5

end Dirichlet

end Primes

/-! ### The `L`-series on `Re s > 3` -/

section Analytic

open NumberField Ideal TauTrack TauTrack.S54 TauTrack.S56 TauTrack.S69 TauTrack.S69.CycloTwelve
  TauTrack.S69.HeckeSplit TauTrack.S69.PsiIdeal TauTrack.S69.PsiPrimes TauTrack.HodgeRho.PsiCross
  ArithmeticFunction TauCeti

/-- `nᵏ f(n) n^{−s} = f(n) n^{−(s − k)}`, term by term. -/
theorem term_pow_mul (f : ℕ → ℂ) (k : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n ↦ (n : ℂ) ^ k * f n) s n = LSeries.term f (s - k) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_sub _ _ hn',
      Complex.cpow_natCast, div_div_eq_mul_div]
    ring

theorem hasSum_pow_mul {f : ℕ → ℂ} {k : ℕ} {s a : ℂ} (h : LSeriesHasSum f (s - k) a) :
    LSeriesHasSum (fun n ↦ (n : ℂ) ^ k * f n) s a := by
  unfold LSeriesHasSum at h ⊢
  rwa [funext (term_pow_mul f k s)]

theorem summable_pow_mul {f : ℕ → ℂ} {k : ℕ} {s : ℂ} (h : LSeriesSummable f (s - k)) :
    LSeriesSummable (fun n ↦ (n : ℂ) ^ k * f n) s := by
  unfold LSeriesSummable at h ⊢
  rwa [funext (term_pow_mul f k s)]

theorem shiftAF_apply (k : ℕ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    shiftAF k f n = (n : ℂ) ^ k * f n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [shiftAF, pmul_apply, natCoe_apply, pow_apply, ite_eq_right fun h ↦ hn h.2]
    push_cast
    rfl

theorem hasSum_shiftAF {k : ℕ} {f : ArithmeticFunction ℂ} {s a : ℂ}
    (h : LSeriesHasSum (fun n ↦ f n) (s - k) a) :
    LSeriesHasSum (fun n ↦ shiftAF k f n) s a := by
  rw [funext (shiftAF_apply k f)]
  exact hasSum_pow_mul h

/-- **Powers**: `Σ (f^{⋆m})(n) n^{−s} = (Σ f(n) n^{−s})^m` under absolute convergence. -/
theorem hasSum_pow {f : ArithmeticFunction ℂ} {s a : ℂ}
    (h : LSeriesHasSum (fun n ↦ f n) s a) :
    ∀ m : ℕ, LSeriesHasSum (fun n ↦ (f ^ m) n) s (a ^ m)
  | 0 => by
    have e : (fun n ↦ (f ^ 0 : ArithmeticFunction ℂ) n) = LSeries.delta := by
      funext n
      simp [ArithmeticFunction.one_apply, LSeries.delta]
    rw [e, pow_zero]
    unfold LSeriesHasSum
    rw [funext (LSeries.term_delta s)]
    exact hasSum_ite_eq 1 1
  | m + 1 => by
    rw [pow_succ, pow_succ]
    exact LSeriesHasSum_mul (hasSum_pow h m) h

/-- **The edge input converges absolutely on `Re s > 2`**: `c(n) = n Σ_{N𝔞 = n} w(𝔞)` with `w`
unitary. -/
theorem summable_heckeCancelling {K : Type*} [Field K] [NumberField K] {c : ℕ → ℂ}
    (H : HeckeCancelling K c) {s : ℂ} (hs : 2 < s.re) : LSeriesSummable c s := by
  have h := LSeriesSummable_normCoeff K (summable_idealTerm_of_unitary_of_one_lt_re H.w
    (s := s - (1 : ℕ)) (by rw [Complex.sub_re, Nat.cast_one, Complex.one_re]; linarith))
  have e : c = fun n : ℕ ↦ (n : ℂ) ^ 1 * normCoeff K H.w.toIdealArithmeticFunction n :=
    funext fun n ↦ by rw [pow_one, H.coeff]
  rw [e]
  exact summable_pow_mul h

theorem hasSum_heckeCancelling {K : Type*} [Field K] [NumberField K] {c : ℕ → ℂ}
    (H : HeckeCancelling K c) {s : ℂ} (hs : 3 < s.re) :
    LSeriesHasSum c (s - (1 : ℕ)) (H.L (s - 1)) := by
  have h : 2 < (s - (1 : ℕ)).re := by rw [Complex.sub_re, Nat.cast_one, Complex.one_re]; linarith
  rw [Nat.cast_one] at h ⊢
  rw [H.eq_LSeries h]
  exact (summable_heckeCancelling H h).LSeriesHasSum

variable {s : ℂ}

theorem re_sub_two (hs : 3 < s.re) : 1 < (s - (2 : ℕ)).re := by
  rw [Complex.sub_re, Nat.cast_ofNat, Complex.re_ofNat]; linarith

theorem re_sub_one (hs : 3 < s.re) : 2 < (s - (1 : ℕ)).re := by
  rw [Complex.sub_re, Nat.cast_one, Complex.one_re]; linarith

theorem hasSum_zeta_two (hs : 3 < s.re) :
    LSeriesHasSum (fun n ↦ shiftAF 2 ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) s
      (riemannZeta (s - 2)) := by
  have h := re_sub_two hs
  refine hasSum_shiftAF ?_
  rw [Nat.cast_ofNat] at h ⊢
  exact LSeriesHasSum_iff.mpr ⟨LSeriesSummable_zetaC h, LSeries_zetaC h⟩

theorem hasSum_char_two {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hs : 3 < s.re) :
    LSeriesHasSum (fun n ↦ shiftAF 2 (charAF χ) n) s (χ.LFunction (s - 2)) := by
  have h := re_sub_two hs
  refine hasSum_shiftAF ?_
  rw [Nat.cast_ofNat] at h ⊢
  exact LSeriesHasSum_iff.mpr ⟨LSeriesSummable_charAF χ h, LSeries_charAF χ h⟩

theorem f16AF_eq_rungCoeff : (fun n ↦ f16AF n) = S56.rungCoeff 2 := funext fun n ↦ by
  rw [f16AF, intCoe_apply]
  rfl

theorem f27AF_eq_cRhoC : (fun n ↦ f27AF n) = Zeta12.cRhoC := funext fun n ↦ by
  rw [f27AF, intCoe_apply]
  rfl

theorem hasSum_f16 (hs : 3 < s.re) :
    LSeriesHasSum (fun n ↦ shiftAF 1 f16AF n) s (Lf16 (s - 1)) := by
  have h := re_sub_one hs
  refine hasSum_shiftAF ?_
  rw [Nat.cast_one] at h ⊢
  rw [f16AF_eq_rungCoeff]
  exact LSeriesHasSum_iff.mpr ⟨S62.rungCoeff_two_summable h, S62.LSeries_rungCoeff_two_eq_L h⟩

theorem hasSum_f27 (hs : 3 < s.re) :
    LSeriesHasSum (fun n ↦ shiftAF 1 f27AF n) s (Lf27 (s - 1)) := by
  have h := re_sub_one hs
  refine hasSum_shiftAF ?_
  rw [Nat.cast_one] at h ⊢
  rw [f27AF_eq_cRhoC]
  exact LSeriesHasSum_iff.mpr ⟨Zeta12.cRhoC_summable h, Zeta12.LSeries_cRho_eq_L h⟩

/-- A Dirichlet twist keeps absolute convergence: `|χ(n) f(n)| ≤ |f(n)|`. -/
theorem summable_twist {N : ℕ} (χ : DirichletCharacter ℂ N) {f : ArithmeticFunction ℂ}
    (h : LSeriesSummable (fun n ↦ f n) s) : LSeriesSummable (fun n ↦ (charAF χ).pmul f n) s := by
  refine S62.LSeriesSummable_of_norm_le h fun n ↦ ?_
  rw [pmul_apply, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← χ.apply_eq_toArithmeticFunction_apply hn]
    exact χ.norm_le_one _

/-- **Artin formalism for `α²`, analytically**: `L_K(α², s) = L(f₁₆, s) L(f₁₆ ⊗ χ₋₃, s)` on
`Re s > 2`, from AlphaBetaLocal's `normCoeff_alphaRaw_eq`; both series converge absolutely. -/
theorem heckeAlpha_L_eq (hs : 2 < s.re) :
    heckeAlpha.L s = Lf16 s * LSeries (fun n ↦ f16TwAF n) s := by
  have h16 : LSeriesSummable (fun n ↦ f16AF n) s := by
    rw [f16AF_eq_rungCoeff]
    exact S62.rungCoeff_two_summable hs
  have ht : LSeriesSummable (fun n ↦ f16TwAF n) s := summable_twist chiThree h16
  rw [heckeAlpha.eq_LSeries hs, normCoeff_alphaRaw_eq, LSeries_mul' h16 ht, f16AF_eq_rungCoeff,
    S62.LSeries_rungCoeff_two_eq_L hs]

/-- **Artin formalism for `β²`, analytically**: `L_K(β², s) = L(f₂₇, s) L(f₂₇ ⊗ χ₋₄, s)` on
`Re s > 2`. -/
theorem heckeBeta_L_eq (hs : 2 < s.re) :
    heckeBeta.L s = Lf27 s * LSeries (fun n ↦ f27TwAF n) s := by
  have h27 : LSeriesSummable (fun n ↦ f27AF n) s := by
    rw [f27AF_eq_cRhoC]
    exact Zeta12.cRhoC_summable hs
  have ht : LSeriesSummable (fun n ↦ f27TwAF n) s := summable_twist chiFour h27
  rw [heckeBeta.eq_LSeries hs, normCoeff_betaRaw_eq, LSeries_mul' h27 ht, f27AF_eq_cRhoC,
    Zeta12.LSeries_cRho_eq_L hs]

theorem hasSum_alpha (hs : 3 < s.re) :
    LSeriesHasSum (fun n ↦ shiftAF 1 (normCoeff Kz alphaRaw.toIdealArithmeticFunction) n) s
      (heckeAlpha.L (s - 1)) :=
  hasSum_shiftAF (hasSum_heckeCancelling heckeAlpha hs)

theorem hasSum_beta (hs : 3 < s.re) :
    LSeriesHasSum (fun n ↦ shiftAF 1 (normCoeff Kz betaRaw.toIdealArithmeticFunction) n) s
      (heckeBeta.L (s - 1)) :=
  hasSum_shiftAF (hasSum_heckeCancelling heckeBeta hs)

theorem hasSum_psi (hs : 3 < s.re) :
    LSeriesHasSum (fun n ↦ shiftAF 1 (normCoeff Kz psiRaw.toIdealArithmeticFunction) n) s
      (LPsi (s - 1)) := by
  refine hasSum_shiftAF ?_
  have e : (fun n ↦ normCoeff Kz psiRaw.toIdealArithmeticFunction n) = crossFunC :=
    funext normCoeff_psiRaw_apply
  rw [e]
  exact hasSum_heckeCancelling crossHeckeInput_unconditional hs

theorem hasSum_psiSq (hs : 3 < s.re) :
    LSeriesHasSum (fun n ↦ normCoeff Kz (psiRaw ^ 2).toIdealArithmeticFunction n) s
      (heckePsiSq.L (s - 1)) := by
  rw [heckePsiSq_L_sub_one hs]
  refine LSeriesSummable.LSeriesHasSum ?_
  have e : (fun n ↦ normCoeff Kz (psiRaw ^ 2).toIdealArithmeticFunction n) = fun n : ℕ ↦
      (n : ℂ) ^ 1 * ((n : ℂ) * normCoeff Kz (psiZero ^ 2).toIdealArithmeticFunction n) :=
    funext fun n ↦ by rw [← natCast_sq_mul_normCoeff_psiZero_sq]; ring
  rw [e]
  exact summable_pow_mul (summable_heckeCancelling heckePsiSq (re_sub_one hs))

/-- **`L(H⁴(E_i² × E_ρ²), s) = Σ h4AF(n) n^{−s}`**, absolutely convergent on `Re s > 3`: round 7's
continued product is the Dirichlet series of the convolution `h4AF`. -/
theorem hasSum_h4AF (hs : 3 < s.re) : LSeriesHasSum (fun n ↦ h4AF n) s (LH4Fourfold s) := by
  have h := LSeriesHasSum_mul (LSeriesHasSum_mul (LSeriesHasSum_mul (LSeriesHasSum_mul
    (LSeriesHasSum_mul (LSeriesHasSum_mul (LSeriesHasSum_mul (LSeriesHasSum_mul
    (LSeriesHasSum_mul (hasSum_pow (hasSum_zeta_two hs) 11)
      (hasSum_pow (hasSum_char_two chiThree hs) 3))
      (hasSum_pow (hasSum_char_two chiFour hs) 3)) (hasSum_char_two chiTwelve hs))
      (hasSum_pow (hasSum_f16 hs) 2)) (hasSum_pow (hasSum_f27 hs) 2)) (hasSum_alpha hs))
      (hasSum_beta hs)) (hasSum_pow (hasSum_psi hs) 8)) (hasSum_psiSq hs)
  convert h using 1
  · rfl
  · unfold LH4Fourfold fourfoldRest
    ring

/-- **`L(H⁴(E_i² × E_ρ²), s)` is the Euler product of `Λ⁴H¹` at every `p ≥ 5`**: on `Re s > 3` it
is the absolutely convergent Dirichlet series of `h4AF`, and the Bell series of `h4AF` at
`p ≥ 5` is `det(1 − p^{−s} Frob_p | Λ⁴(H¹(E_i)² ⊕ H¹(E_ρ)²))^{−1}`. -/
theorem LH4Fourfold_eulerFactor :
    (∀ s : ℂ, 3 < s.re → LSeriesHasSum (fun n ↦ h4AF n) s (LH4Fourfold s)) ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ {u u' v v' : ℂ},
        u + u' = (curve32 (ZMod p)).frobeniusTrace → u * u' = p →
        v + v' = (curve27 (ZMod p)).frobeniusTrace → v * v' = p →
        TauTrack.bell p h4AF * lambdaFour (C u) (C u') (C v) (C v') X = 1 :=
  ⟨fun _ hs ↦ hasSum_h4AF hs, fun _ _ h5 _ _ _ _ hu hu' hv hv' ↦
    bell_h4AF_mul_lambdaFour h5 hu hu' hv hv'⟩

end Analytic

end TauTrack.HodgeRho.FourfoldEuler
