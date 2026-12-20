module

public import TauTrack.S73.JointHecke
public import TauTrack.Braiding.ShimuraRay

/-!
# Every square class of the cube's weight-`11/2` form, unconditionally

`ShimuraRay.lean` proves the Shimura correspondence on each square class `t·□` from the `T(p²)`
relations; S73's `JointHecke.heckeRel_P4Z` (imported read-only) proves those relations for the
cube's harmonic `P₄` at every odd prime, with `λ_p = (1/16) ∑_{N(γ) = p} P₄(γiγ̄)` over the
Lipschitz quaternions (`RotationAverage.lam`). Together, for every `t` with no odd square factor
and `b(n) = ∑_{|y|² = n} P₄(y)`:

* `twLift_P4Z`: **`A_t(n) = ∑_{d ∣ n} χ_t(d)d⁴ b(tn²/d²) = b(t) a(n)`**, with
  `∑ a(n)n^{−s} = (1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_pp^{−s} + p^{9−2s})⁻¹`.
* `ray_P4Z`: **`b(tm²) = b(t) · ((μχ_tm⁴) ⋆ a)(m)`** for every `m ≥ 1`.
* `LSeries_ray_P4Z_eq`: for `Re s > 11`, **`∑_m b(tm²)m^{−s} = b(t) L(a, s)/L(s − 4, χ_t)`**.
* `hurwitz_twLift_P4Z`, `hasSum_twLift_P4Z`: **every class lifts to the Hurwitz theta series**,
  `48 A_t(n) = b(t) ∑_{N(γ) = n} P₄(γiγ̄)` and `768 ∑ A_t(n)qⁿ = b(t)(θ₀ + θ_h)`.
* `twLift_P4Z_two`: the class `2·□` (`b(2) = −24`) as a worked case.
* `cubeSum_P4Z_class_seven`, `sq_ray_P4Z`: the empty classes `t ≡ 7 (mod 8)`, and Waldspurger's
  formula reduced to its squarefree part: `b(tm²)² = b(t)² · ((μχ_tm⁴) ⋆ a)(m)²`.

Classical: Shimura (1973) for the correspondence and the ray identity; Pall (1940) and Venkov (1929)
for the quaternion counts behind `λ_p`. No novelty is claimed.
-/

@[expose] public section

open Complex Finset ArithmeticFunction
open scoped Real UpperHalfPlane

namespace TauTrack.Braiding.ShimuraRayJoint

open ShimuraLift ShimuraRay

/-- The `T(p²)` relations of `P₄` at every odd prime (S73), in the weight-`e + 3/2` form. -/
theorem heckeRelW_P4Z (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    HeckeRelW 4 (cubeSum P4Z) p (S73.RotationAverage.lam p) :=
  heckeRelW_four.mpr (S73.JointHecke.heckeRel_P4Z p hp hp2)

/-- **The twisted lift of every square class**: `A_t = b(t) · a`. -/
theorem twLift_P4Z {t : ℕ} (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) (n : ℕ) :
    twLift 4 (cubeSum P4Z) t n =
      cubeSum P4Z t * heckeEuler (lamW 16 S73.RotationAverage.lam) (cW 4) n :=
  twLift_eq_of_heckeRelW 4 _ t 16 _ (cubeSum_four_mul P4Z_smul) heckeRelW_P4Z ht n

/-- **The ray identity**: `b(tm²) = b(t) · ((μχ_tm⁴) ⋆ a)(m)`. -/
theorem ray_P4Z {t : ℕ} (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) {m : ℕ} (hm : m ≠ 0) :
    cubeSum P4Z (t * m ^ 2) = cubeSum P4Z t *
      (twInv 4 t * heckeEuler (lamW 16 S73.RotationAverage.lam) (cW 4)) m :=
  ray_eq_of_heckeRelW 4 _ t 16 _ (cubeSum_four_mul P4Z_smul) heckeRelW_P4Z ht hm

/-- **The ray as a quotient of `L`-series**: for `Re s > 11`,
`∑_m b(tm²)m^{−s} = b(t) L(a, s)/L(s − 4, χ_t)`. -/
theorem LSeries_ray_P4Z_eq {t : ℕ} (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) {s : ℂ}
    (hs : 11 < s.re) :
    LSeries (fun m ↦ ((ray (cubeSum P4Z) t m : ℤ) : ℂ)) s =
      cubeSum P4Z t * LSeries (fun n ↦
        ((heckeEuler (lamW 16 S73.RotationAverage.lam) (cW 4) n : ℤ) : ℂ)) s /
        LSeries (fun m ↦ ((rayChi t m : ℤ) : ℂ)) (s - 4) :=
  LSeries_ray_P4Z _ S73.JointHecke.heckeRel_P4Z ht hs

/-- **Every square class lifts to the Hurwitz theta series**:
`48 A_t(n) = b(t) ∑_{N(γ) = n} P₄(γiγ̄)`. -/
theorem hurwitz_twLift_P4Z {t : ℕ} (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) {n : ℕ}
    (hn : 0 < n) :
    48 * twLift 4 (cubeSum P4Z) t n =
      cubeSum P4Z t * ∑ V ∈ HopfCount.hur n, P4Z (HopfCount.hopfH V) := by
  have h := hurwitz_twLift P4Z_smul _ S73.JointHecke.heckeRel_P4Z ht hn
  rw [cubeSum_P4Z_one] at h
  linear_combination h

/-- **`768 ∑ A_t(n)qⁿ = b(t)(θ₀ + θ_h)`** for every class `t·□`. -/
theorem hasSum_twLift_P4Z {t : ℕ} (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ 768 * (twLift 4 (cubeSum P4Z) t n : ℂ) * cexp (2 * π * I * n * τ))
      (cubeSum P4Z t * (HurwitzTheta.hurThetaVec τ 0 +
        HurwitzTheta.hurThetaVec τ HurwitzTheta.hClass)) :=
  HurwitzTheta.hasSum_twLift _ S73.JointHecke.heckeRel_P4Z ht τ

/-- `b(2) = −24`. -/
theorem cubeSum_P4Z_two : cubeSum P4Z 2 = -24 := by decide

/-- **The class `2·□`**: `∑_{d ∣ n} χ₂(d)d⁴ b(2n²/d²) = −24 a(n)`, `χ₂ = (−2/·)` on odd `d`. -/
theorem twLift_P4Z_two (n : ℕ) :
    twLift 4 (cubeSum P4Z) 2 n =
      -24 * heckeEuler (lamW 16 S73.RotationAverage.lam) (cW 4) n := by
  have ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ 2 := fun p hp _ h ↦ by
    have h4 : p ^ 2 ≤ 2 := Nat.le_of_dvd two_pos h
    have := hp.two_le
    nlinarith
  rw [twLift_P4Z ht n, cubeSum_P4Z_two]

/-- **The empty classes of `P₄`**: `b(tm²) = 0` for `t ≡ 7 (mod 8)`, `m ≥ 1`. -/
theorem cubeSum_P4Z_class_seven {t : ℕ} (ht : t % 8 = 7) {m : ℕ} (hm : m ≠ 0) :
    cubeSum P4Z (t * m ^ 2) = 0 :=
  cubeSum_class_seven (c := 16) (fun y ↦ by rw [P4Z_smul]; norm_num) ht hm

/-- **Waldspurger's formula reduces to squarefree `t`.** For `t` free of odd squares,
`b(tm²)² = b(t)² · ((μχ_tm⁴) ⋆ a)(m)²`: the squares of a whole class are fixed by the square of
its generator, which Waldspurger's theorem ties to `L(f ⊗ χ_{−t}, 5)` (not proved here). -/
theorem sq_ray_P4Z {t : ℕ} (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) {m : ℕ} (hm : m ≠ 0) :
    cubeSum P4Z (t * m ^ 2) ^ 2 = cubeSum P4Z t ^ 2 *
      ((twInv 4 t * heckeEuler (lamW 16 S73.RotationAverage.lam) (cW 4)) m) ^ 2 := by
  rw [ray_P4Z ht hm, mul_pow]

end TauTrack.Braiding.ShimuraRayJoint
