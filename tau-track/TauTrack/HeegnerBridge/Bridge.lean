module

public import TauTrack.HeegnerBridge.Heegner

/-!
# The modular bridge: coordinates of a parametrisation and Heegner points on the curve

A `ModularBridge N W` is the level-specific input of the construction of Heegner points on an
elliptic curve `W/ℚ` of conductor `N`: two functions `x`, `y` on `X₀(N)` with poles at the cusps
and rational expansions at both cusps, satisfying the Weierstrass equation of `W`.

From a bridge, a Heegner prime `𝔫 | N` of an imaginary quadratic field `K` and a class
`c ∈ Pic(O_f)` (`N ∤ f`, classes of `𝔫`, `𝔫'` distinct in `Pic(O_f)`, units `±1`) one gets a pair
`(B.X c, B.Y c)` of elements of the ring class field `K[f]` lying on `W`
(`ModularBridge.equation_heegner`), whose image under the complex embedding is the point
`(x(τ), y(τ))` at a Heegner point `τ` for `c`, and which the Artin automorphism of `g` sends to
the pair for `g ⋆ c`. This is condition (S1) of a ring class Heegner system together with the
Galois action, at every level.

The Fricke involution exchanges the Heegner points for `𝔫` and for `𝔫'`
(`isHeegnerPoint_fricke`).
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open scoped MatrixGroups Manifold Classical

noncomputable section

namespace TauTrack.HeegnerBridge

/-- **The modular bridge at level `N`** for a Weierstrass curve `W/ℚ`: coordinate functions of a
parametrisation `X₀(N) → W`, holomorphic on the upper half-plane, with rational `q`-expansions at
both cusps. -/
structure ModularBridge (N : ℕ) [NeZero N] (W : WeierstrassCurve ℚ) where
  /-- The `x`-coordinate of the parametrisation. -/
  x : ℍ → ℂ
  /-- The `y`-coordinate of the parametrisation. -/
  y : ℍ → ℂ
  hx : IsGamma0Fn N ℚ x
  hy : IsGamma0Fn N ℚ y
  /-- The Weierstrass equation of `W`. -/
  equation : ∀ τ : ℍ, (W⁄ℂ).toAffine.Equation (x τ) (y τ)

section

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} (B : ModularBridge N W)
  {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
  (f : ℕ) [NeZero f]

/-- The `x`-coordinate in `K[f]` of the Heegner point for the class `c`. -/
def ModularBridge.X (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  heegnerValue hK ψ H f (B.hx.ratExpr Fact.out) hNf c

/-- The `y`-coordinate in `K[f]` of the Heegner point for the class `c`. -/
def ModularBridge.Y (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  heegnerValue hK ψ H f (B.hy.ratExpr Fact.out) hNf c

theorem ModularBridge.psi_X (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (B.X hK ψ H f hNf c) = B.x τ :=
  psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ

theorem ModularBridge.psi_Y (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (B.Y hK ψ H f hNf c) = B.y τ :=
  psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ

/-- **(S1) at every level**: the pair `(X c, Y c)` is a point of `W` over the ring class field
`K[f]`. -/
theorem ModularBridge.equation_heegner (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) :
    ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Equation (B.X hK ψ H f hNf c)
      (B.Y hK ψ H f hNf c) := by
  have hτ := heegnerTau_spec hK ψ H f hNf c
  have heq := B.equation (heegnerTau hK ψ H f hNf c)
  rw [Affine.equation_iff] at heq ⊢
  apply RatExpr.psiRCF_injective ψ f
  rw [← B.psi_X hK ψ H f hNf hunit hnd c hτ, ← B.psi_Y hK ψ H f hNf hunit hnd c hτ] at heq
  have hcoe : ∀ a : ℚ, RatExpr.psiRCF ψ f
      (algebraMap K (ringClassFieldOf K f) (algebraMap ℚ K a)) = algebraMap ℚ ℂ a := fun a ↦ by
    rw [eq_ratCast, eq_ratCast, map_ratCast, map_ratCast]
  simp only [map_add, map_mul, map_pow]
  simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map, hcoe] using heq

/-- **The Galois action on the coordinates**: `σ_g (X c, Y c) = (X (g ⋆ c), Y (g ⋆ c))`. -/
theorem ModularBridge.artin_X (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (B.X hK ψ H f hNf c) =
      B.X hK ψ H f hNf (RatExpr.star hK ψ f g c) :=
  artin_heegnerValue hK ψ H f _ hNf g c

theorem ModularBridge.artin_Y (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (B.Y hK ψ H f hNf c) =
      B.Y hK ψ H f hNf (RatExpr.star hK ψ f g c) :=
  artin_heegnerValue hK ψ H f _ hNf g c

/-! ## The Fricke involution on Heegner points -/

/-- The Heegner prime with the two primes above `N` exchanged. -/
def HeegnerPrime.swap : HeegnerPrime K N := ⟨H.𝔫', H.𝔫, H.absNorm_𝔫', H.absNorm_𝔫⟩

omit [NeZero N] in
/-- The classes of `𝔫` and `𝔫'` in `Pic(O_f)` are inverse to each other when `𝔫𝔫' = (N)`. -/
theorem HeegnerPrime.cls_mul_cls' (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hNf : ¬ N ∣ f) :
    H.cls hK f hNf * H.cls' hK f hNf = 1 := by
  rw [HeegnerPrime.cls, HeegnerPrime.cls', ← map_mul, (intAddMulOrder K f).picClass_eq_one_iff]
  exact ⟨(N : 𝓞 K), Subalgebra.natCast_mem _ N, hmul⟩

/-- **The Fricke involution exchanges the two families of Heegner points**: if `τ` is a Heegner
point for `(𝔫, c)`, then `w_N τ = −1/(Nτ)` is a Heegner point for `(𝔫', [𝔫] c)`. -/
theorem isHeegnerPoint_fricke (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hNf : ¬ N ∣ f)
    (c : Pic (intAddMulOrder K f)) {τ : ℍ} (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    IsHeegnerPoint hK ψ H.swap f hNf (H.cls hK f hNf * c) (fricke N τ) := by
  have h1 : j (fricke N τ) = jN N τ := congrFun (j_comp_fricke N) τ
  have h2 : jN N (fricke N τ) = j τ := congrFun (jN_comp_fricke N) τ
  refine ⟨h1.trans hτ.2, h2.trans ?_⟩
  have hsw : H.swap.cls hK f hNf = H.cls' hK f hNf := rfl
  rw [hτ.1, hsw, ← mul_assoc, mul_comm (H.cls' hK f hNf), H.cls_mul_cls' hK f hmul hNf, one_mul]

end

end TauTrack.HeegnerBridge
