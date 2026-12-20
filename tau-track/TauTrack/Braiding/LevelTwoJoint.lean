module

public import TauTrack.Braiding.HurwitzGammaZero
public import TauTrack.S73.LevelTwoNewform

/-!
# The level-`2` weight-`10` newform, unconditionally (S76 with S73)

S76's `HurwitzGammaZero.thetaQ` puts `Θ_Q(0) + Θ_Q(h)`, the `P₄ ∘ Hopf`-weighted theta series of
the Hurwitz order `√2 𝒪 ≅ D₄`, in `S₁₀(Γ₀(2))`. S73's `LevelTwoNewform` (imported read-only)
builds `f₂ = η⁸(z)η⁸(2z)Θ_{D₄}(z)`, its Fricke sign and functional equation, and proves by
Sturm's bound that any such cusp form equals `768 f₂`. Joined:

* `thetaQ_eq`: **`Θ_Q(0) + Θ_Q(h) = 768 η⁸(z)η⁸(2z)Θ_{D₄}(z)`**.
* `coeff_f2`: **`a_n(f₂)` is the Euler product
  `(1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_p p^{−s} + p^{9−2s})⁻¹`** of the rotation averages.
* `coeff_f2_prime`: **`a_p(f₂) = λ_p = (1/16) ∑_{N(γ) = p} P₄(γiγ̄)`** at every odd prime.

So the cube's weight-`11/2` form `∑ b(n)qⁿ` (`b(n) = ∑_{|y|² = n} P₄(y)`) corresponds under
Shimura's map to the newform `2.10.a.a`, with every square class `t·□` giving `b(t)·f₂`
(`ShimuraRayJoint.hasSum_twLift_P4Z`). Classical: Shimura (1973), Sturm (1987), Atkin–Lehner
(1970). No novelty is claimed.
-/

@[expose] public section

namespace TauTrack.Braiding.LevelTwoJoint

open HurwitzGammaZero S73.LevelTwo

/-- **`Θ_Q(0) + Θ_Q(h) = 768 f₂`**, `f₂ = η⁸(z)η⁸(2z)Θ_{D₄}(z)`. -/
theorem thetaQ_eq : thetaQ = (768 : ℂ) • f2 :=
  eq_768_f2 thetaQ thetaQ_apply

/-- **The coefficients of the newform are the Hurwitz Euler product**. -/
theorem coeff_f2 (n : ℕ) : (UpperHalfPlane.qExpansion 1 f2).coeff n = aLift n :=
  (newform_eigenvalues thetaQ thetaQ_apply).2.1 n

/-- **`a_p(f₂) = λ_p`** at every odd prime, with `λ_p` the rotation average of `P₄`. -/
theorem coeff_f2_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (UpperHalfPlane.qExpansion 1 f2).coeff p = S73.RotationAverage.lam p :=
  (newform_eigenvalues thetaQ thetaQ_apply).2.2 p hp hp2

end TauTrack.Braiding.LevelTwoJoint
