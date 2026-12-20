module

public import TauTrack.HeegnerBridge.Rationality
public import TauTrack.Heegner.MainTheoremCM

/-!
# Values at CM points of functions on `X₀(N)`

Let `N` be prime and `F` a function on `X₀(N)` with poles at the cusps and rational expansions at
both cusps (`IsGamma0Fn N ℚ F`). By `exists_rational_expression` with the separating function
`j(N·)` there are `D, G₀, …, G_N ∈ ℚ[X]` with

  `F(τ) · D(j(τ)) = ∑ₐ Gₐ(j(τ)) · j(Nτ)ᵃ`,   `D(j(τ)) = ∏_{i<k} (s_k − s_i)²`,

the `s_i` being the values of `j(N·)` on the fibre above `j(τ)`. Such a pair is a `RatExpr N F`.

Let `K` be imaginary quadratic, `f ≥ 1`, and `c, c' ∈ Pic(O_f)`. For a point `τ` with
`j(τ) = j(c)` and `j(Nτ) = j(c')` at which `D(j(c)) ≠ 0`, the value `F(τ)` is the image under the
complex embedding of the element

  `E.value (jRCF c) (jRCF c') = (∑ₐ Gₐ(j(c)) j(c')ᵃ) / D(j(c))`

of the ring class field `K[f]` (`RatExpr.psi_value`), and the Artin automorphism of `g ∈ Pic(O_f)`
sends this element to the one attached to `(g ⋆ c, g ⋆ c')`, where `g ⋆ c = g^{±1} c` with the
global sign `cmSign` (`RatExpr.artin_value`). This is Shimura reciprocity for the whole class of
functions, with the main theorem of complex multiplication for `j` as the only arithmetic input:
no level-specific identity enters.

## Main results

* `RatExpr`, `IsGamma0Fn.ratExpr`, `RatExpr.value`.
* `RatExpr.psi_value`, `RatExpr.artin_value`, `RatExpr.D_ne_zero_artin`.
* `RatExpr.eq_of_j_eq_of_jN_eq`: where `D ≠ 0`, the value of `F` depends on `(j, j(N·))` only.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Kolyvagin
open scoped MatrixGroups Manifold

noncomputable section

namespace TauTrack.HeegnerBridge

/-- A rational expression of `F` through `j` and `j(N·)`: polynomials `D, G₀, …, G_N` over `ℚ`
with `F · D(j) = ∑ₐ Gₐ(j) j(N·)ᵃ` and `D(j)` the squared Vandermonde determinant of the values of
`j(N·)` on the fibre. -/
structure RatExpr (N : ℕ) [NeZero N] (F : ℍ → ℂ) where
  /-- The denominator, a polynomial in `j`. -/
  D : ℚ[X]
  /-- The numerator coefficients. -/
  G : Fin (N + 1) → ℚ[X]
  hD : ∀ τ : ℍ, aeval (j τ) D = (Matrix.vandermonde (orbitVal N (jN N) τ)).det ^ 2
  hG : ∀ τ : ℍ, F τ * aeval (j τ) D = ∑ a : Fin (N + 1), aeval (j τ) (G a) * jN N τ ^ (a : ℕ)

variable {N : ℕ} [NeZero N] {F : ℍ → ℂ}

theorem IsGamma0Fn.nonempty_ratExpr (hN : N.Prime) (hF : IsGamma0Fn N ℚ F) :
    Nonempty (RatExpr N F) := by
  obtain ⟨D, G, h⟩ := exists_rational_expression hN hF ((isGamma0Fn_jN N).baseChange ℚ)
  exact ⟨⟨D, G, fun τ ↦ (h τ).1, fun τ ↦ by simpa using (h τ).2 0⟩⟩

/-- A rational expression of a function of the class over `ℚ`. -/
def IsGamma0Fn.ratExpr (hN : N.Prime) (hF : IsGamma0Fn N ℚ F) : RatExpr N F :=
  (hF.nonempty_ratExpr hN).some

namespace RatExpr

variable (E : RatExpr N F)

/-- The value `(∑ₐ Gₐ(x) yᵃ) / D(x)` of the rational expression at a pair `(x, y)` of a field of
characteristic zero. -/
def value {L : Type*} [Field L] [Algebra ℚ L] (x y : L) : L :=
  (∑ a : Fin (N + 1), aeval x (E.G a) * y ^ (a : ℕ)) / aeval x E.D

theorem map_aeval {L L' : Type*} [Field L] [Field L'] [Algebra ℚ L] [Algebra ℚ L']
    (φ : L →+* L') (x : L) (P : ℚ[X]) : φ (aeval x P) = aeval (φ x) P := by
  have h := Polynomial.aeval_algHom_apply φ.toRatAlgHom x P
  exact h.symm

theorem map_value {L L' : Type*} [Field L] [Field L'] [Algebra ℚ L] [Algebra ℚ L']
    (φ : L →+* L') (x y : L) : φ (E.value x y) = E.value (φ x) (φ y) := by
  simp only [value, map_div₀, map_sum, map_mul, map_pow, map_aeval]

theorem D_ne_zero_of_injective {τ : ℍ} (h : Function.Injective (orbitVal N (jN N) τ)) :
    aeval (j τ) E.D ≠ 0 := by
  rw [E.hD]
  exact (vandermonde_orbitVal_det_ne_zero_iff _ _).mpr h

theorem eq_value {τ : ℍ} (h : aeval (j τ) E.D ≠ 0) : F τ = E.value (j τ) (jN N τ) := by
  rw [value, ← E.hG, mul_div_assoc, div_self h, mul_one]

/-- Where the denominator does not vanish, `F` depends on `(j, j(N·))` only. -/
theorem eq_of_j_eq_of_jN_eq {τ τ' : ℍ} (h : aeval (j τ) E.D ≠ 0) (hj : j τ = j τ')
    (hjN : jN N τ = jN N τ') : F τ = F τ' := by
  rw [E.eq_value h, E.eq_value (hj ▸ h), hj, hjN]

section CM

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]

/-- The complex embedding of the ring class field induced by `ψ`. -/
def psiRCF : ringClassFieldOf K f →+* ℂ := ψ.comp (ringClassFieldOf K f).val.toRingHom

omit [IsTotallyComplex K] in
theorem psiRCF_apply (x : ringClassFieldOf K f) :
    psiRCF ψ f x = ψ ((ringClassFieldOf K f).val x) := rfl

omit [IsTotallyComplex K] in
theorem psiRCF_injective : Function.Injective (psiRCF (K := K) ψ f) := RingHom.injective _

theorem psiRCF_jRCF (c : Pic (intAddMulOrder K f)) :
    psiRCF ψ f (jRCF K hK ψ f c) = jPic K hK ψ f c := psi_jRCF hK ψ f c

/-- The element of the ring class field `K[f]` attached to a pair of classes. -/
def cmValue (c c' : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  E.value (jRCF K hK ψ f c) (jRCF K hK ψ f c')

theorem aeval_jPic_D (c : Pic (intAddMulOrder K f)) :
    aeval (jPic K hK ψ f c) E.D = psiRCF ψ f (aeval (jRCF K hK ψ f c) E.D) := by
  rw [map_aeval, psiRCF_jRCF]

theorem D_jRCF_ne_zero_iff (c : Pic (intAddMulOrder K f)) :
    aeval (jRCF K hK ψ f c) E.D ≠ 0 ↔ aeval (jPic K hK ψ f c) E.D ≠ 0 := by
  rw [aeval_jPic_D, Ne, Ne, map_eq_zero_iff _ (psiRCF_injective ψ f)]

/-- **The value at a CM point lies in the ring class field.** -/
theorem psi_value {c c' : Pic (intAddMulOrder K f)} {τ : ℍ}
    (hj : j τ = jPic K hK ψ f c) (hjN : jN N τ = jPic K hK ψ f c')
    (hD : aeval (jPic K hK ψ f c) E.D ≠ 0) :
    psiRCF ψ f (E.cmValue hK ψ f c c') = F τ := by
  rw [cmValue, map_value, psiRCF_jRCF, psiRCF_jRCF, ← hj, ← hjN]
  exact (E.eq_value (hj ▸ hD)).symm

/-- The action of `g ∈ Pic(O_f)` on classes through the global sign of the main theorem of
complex multiplication. -/
def star (g c : Pic (intAddMulOrder K f)) : Pic (intAddMulOrder K f) :=
  if cmSign K hK ψ f then g * c else g⁻¹ * c

theorem artin_jRCF (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (jRCF K hK ψ f c) =
      jRCF K hK ψ f (star hK ψ f g c) :=
  ringClassArtinEquiv_jRCF hK ψ f g c

/-- **Shimura reciprocity for the class of functions**: the Artin automorphism of `g` sends the
element attached to `(c, c')` to the element attached to `(g ⋆ c, g ⋆ c')`. -/
theorem artin_value (g c c' : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (E.cmValue hK ψ f c c') =
      E.cmValue hK ψ f (star hK ψ f g c) (star hK ψ f g c') := by
  have h := E.map_value
    ((ringClassArtinEquiv (intAddMulOrder K f) g : ringClassFieldOf K f ≃ₐ[K]
      ringClassFieldOf K f) : ringClassFieldOf K f →+* ringClassFieldOf K f)
    (jRCF K hK ψ f c) (jRCF K hK ψ f c')
  rw [cmValue, cmValue, ← artin_jRCF, ← artin_jRCF]
  exact h

/-- The non-vanishing of the denominator is stable under the Artin action. -/
theorem D_ne_zero_artin (g c : Pic (intAddMulOrder K f))
    (hD : aeval (jPic K hK ψ f c) E.D ≠ 0) :
    aeval (jPic K hK ψ f (star hK ψ f g c)) E.D ≠ 0 := by
  rw [← D_jRCF_ne_zero_iff] at hD ⊢
  rw [← artin_jRCF]
  have h := map_aeval
    ((ringClassArtinEquiv (intAddMulOrder K f) g : ringClassFieldOf K f ≃ₐ[K]
      ringClassFieldOf K f) : ringClassFieldOf K f →+* ringClassFieldOf K f)
    (jRCF K hK ψ f c) E.D
  intro h0
  apply hD
  have h1 : (ringClassArtinEquiv (intAddMulOrder K f) g) (aeval (jRCF K hK ψ f c) E.D) = 0 :=
    h.trans h0
  exact (map_eq_zero_iff _ (AlgEquiv.injective _)).mp h1

end CM

end RatExpr

end TauTrack.HeegnerBridge
