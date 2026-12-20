module

public import TauTrack.S73.RotationAverage
public import TauTrack.Braiding.HurwitzTheta

/-!
# The joint statement: weight `11/2`, its Hecke relations, and the weight-`10` lift

S73-PLAN §12, round 8, joined with S76 §1k (`TauTrack/Braiding/HarmonicTheta.lean`,
`ShimuraLift.lean`, `HurwitzTheta.lean`, imported read-only).

* `hasSum_cube`: **the `q`-expansion of the weight-`11/2` form.** The `0`-component of the
  `P₄`-weighted theta vector of `√2 ℤ³` is `(4/5) ∑_n B(n) qⁿ`, `B(n) = ∑_{|k|² = n} P₄(k)`
  (from `cubeThetaVecP4_zero_int`, regrouped by shells; summability from the lattice sum).
* `joint_weight_eleven_halves`: **the joint statement.** That theta vector is a vector-valued
  modular form of weight `11/2` for `Mp₂(ℤ)` (`cubeThetaVecP4_mslash`), its `0`-component is
  `(4/5) ∑ B(n) qⁿ`, and for every odd prime `p` and every `n`,
  `B(p²n) + (−n/p) p⁴ B(n) + [p² ∣ n] p⁹ B(n/p²) = λ_p B(n)` (`RotationAverage.heckeB_all`),
  `λ_p = (1/16) ∑_{N(γ) = p} P₄(γiγ̄)` over the Lipschitz quaternions.
* `heckeRel_P4Z`: the same relations in the form `ShimuraLift.HeckeRel` (`B` is
  `ShimuraLift.cubeSum P4Z`, `cubeSum_P4Z_eq_B`).
* `joint_weight_ten`: **the lift, unconditionally.** The `P₄ ∘ Hopf`-weighted theta vector of
  `√2 ℤ⁴` is modular of weight `10` (`HurwitzTheta.hurThetaVec_mslash`), and its components
  `0 + h` are `768 ∑ a(n) qⁿ` with
  `∑ a(n) n^{−s} = (1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_p p^{−s} + p^{9−2s})⁻¹`: the hypothesis of
  `HurwitzTheta.hasSum_eulerProduct` is discharged by `heckeRel_P4Z`.
* `lift_prime`, `sum_hur_prime`: at a prime, the lift coefficient is `A(p) = 12 λ_p`, and the
  Hurwitz sum `∑_{N(γ) = p} P₄(γiγ̄)` is three times the Lipschitz sum `16 λ_p`.

Classical: Shimura (1973) for the correspondence between weights `11/2` and `10`; Niwa (1975)
and Shintani (1975) for theta lifts; Eichler (1955) and Ponomarev (1976) for theta series of
quaternion orders; Hurwitz (1919) for the order; Pall (1940) and Venkov (1929) for the
neighbour counts. No novelty is claimed.
-/

@[expose] public section

open Complex Finset
open scoped Real UpperHalfPlane

namespace TauTrack.S73.JointHecke

open QuaternionNeighbours GalerkinEnergy LatticeShells PallCount RotationAverage
open TauTrack.Braiding TauTrack.Braiding.HarmonicTheta TauTrack.Braiding.Metaplectic TauCeti
  ZLattice

/-- The scalar `√2` is nonzero (for the lattice instances of `√2 ℤ³` and `√2 ℤ⁴`). -/
local instance : NeZero √(2 : ℝ) := ⟨Real.sqrt_ne_zero'.mpr two_pos⟩

/-! ### The two normalisations of `B` -/

theorem shell3_eq_shell (m : ℕ) : HopfCount.shell3 m = shell m := by
  ext y
  rw [HopfCount.mem_shell3, mem_shell_iff, ← Nat.cast_inj (R := ℤ), normSq_cast,
    Fin.sum_univ_three]

/-- `ShimuraLift.cubeSum P4Z = B`. -/
theorem cubeSum_P4Z_eq_B (m : ℕ) : ShimuraLift.cubeSum ShimuraLift.P4Z m = B m := by
  rw [ShimuraLift.cubeSum, shell3_eq_shell, B, shellSum]
  rfl

/-- **The `T(p²)` relations for every odd prime**, in the form `ShimuraLift.HeckeRel`. -/
theorem heckeRel_P4Z (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ShimuraLift.HeckeRel (ShimuraLift.cubeSum ShimuraLift.P4Z) p (lam p) := by
  intro n
  simp only [cubeSum_P4Z_eq_B]
  exact heckeB_all p n hp hp2

/-! ### The `q`-expansion of the weight-`11/2` form -/

/-- A term of the lattice sum of `√2 ℤ³`, in coordinates. -/
theorem cube_term (τ : ℍ) (k : Fin 3 → ℤ) :
    cubeP4 (cubeVec k) * cexp (π * I * (‖cubeVec k‖ ^ 2 : ℝ) * τ) =
      4 / 5 * ((P4 k : ℂ) * cexp (2 * π * I * (normSq k : ℂ) * τ)) := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hn : (normSq k : ℂ) = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 := by
    have := congrArg (Int.cast : ℤ → ℂ) (normSq_cast k)
    push_cast at this
    exact this
  rw [cubeP4, norm_sq_cubeVec, hn]
  simp only [cubeVec_apply, Fin.sum_univ_three, P4, P4c]
  push_cast
  simp only [show ∀ X : ℂ, (π : ℂ) * I * (2 * X) * τ = 2 * π * I * X * τ from fun X ↦ by ring]
  linear_combination (((√2 : ℝ) : ℂ) ^ 2 + 2) * ((k 0 : ℂ) ^ 4 + (k 1 : ℂ) ^ 4 + (k 2 : ℂ) ^ 4) *
    cexp (2 * π * I * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * τ) * hs

/-- A term of `cubeThetaVecP4_zero_int`, in terms of `P₄` and `|k|²`. -/
theorem cube_term_int (τ : ℍ) (k : Fin 3 → ℤ) :
    (∑ i, (k i : ℂ) ^ 4 - 3 / 5 * (∑ i, (k i : ℂ) ^ 2) ^ 2) *
        cexp (2 * π * I * ((∑ i, k i ^ 2 : ℤ) : ℂ) * τ) =
      1 / 5 * ((P4 k : ℂ) * cexp (2 * π * I * (normSq k : ℂ) * τ)) := by
  have hn : (normSq k : ℂ) = ((∑ i, k i ^ 2 : ℤ) : ℂ) := by
    rw [Fin.sum_univ_three, ← normSq_cast]; push_cast; rfl
  rw [hn]
  simp only [P4, P4c, Fin.sum_univ_three]
  push_cast
  ring

theorem summable_cube (τ : ℍ) :
    Summable fun k : Fin 3 → ℤ => (P4 k : ℂ) * cexp (2 * π * I * (normSq k : ℂ) * τ) := by
  have hL : Summable fun ℓ : cubeLattice =>
      cubeP4 ℓ * cexp (π * I * (‖(ℓ : EuclideanSpace ℝ (Fin 3))‖ ^ 2 : ℝ) * τ) := by
    refine (summable_sum fun q (_ : q ∈ Finset.univ) =>
      (summable_thetaCosetH_term cubeLattice (cubeU q) (cubeV q) 4 0 τ).mul_left
        (1 / 10 : ℂ)).congr fun ℓ => ?_
    simp only [zero_add]
    rw [cubeP4_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h2 := (cubeEquiv.summable_iff).mpr hL
  refine (h2.mul_left (5 / 4 : ℂ)).congr fun k => ?_
  change 5 / 4 * (cubeP4 (cubeVec k) * cexp (π * I * (‖cubeVec k‖ ^ 2 : ℝ) * τ)) = _
  rw [cube_term]
  ring

/-- **The `q`-expansion of the weight-`11/2` form**: `Θ_{P₄}(τ)(0) = (4/5) ∑_n B(n) qⁿ`. -/
theorem hasSum_cube (τ : ℍ) :
    HasSum (fun n : ℕ => 4 / 5 * (B n : ℂ) * cexp (2 * π * I * n * τ)) (cubeThetaVecP4 τ 0) := by
  have hz : cubeThetaVecP4 τ 0 = ∑' k : Fin 3 → ℤ,
      4 / 5 * ((P4 k : ℂ) * cexp (2 * π * I * (normSq k : ℂ) * τ)) := by
    rw [cubeThetaVecP4_zero_int, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [cube_term_int]
    ring
  rw [hz]
  have h := ((summable_cube τ).mul_left (4 / 5 : ℂ)).hasSum.tsum_fiberwise LatticeShells.normSq
  convert h using 1
  funext n
  have hset : LatticeShells.normSq ⁻¹' {n} = ((shell n : Finset Wave) : Set Wave) := by
    ext k
    simp [mem_shell_iff]
  rw [hset, Finset.tsum_subtype' (shell n) fun k : Wave =>
    4 / 5 * ((P4 k : ℂ) * cexp (2 * π * I * (LatticeShells.normSq k : ℂ) * τ)), B, shellSum]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_shell_iff.mp hk]
  ring

/-! ### The joint statements -/

/-- **The joint statement in weight `11/2`.** The `P₄`-weighted theta vector of `√2 ℤ³` is a
vector-valued modular form of weight `11/2` for `Mp₂(ℤ)`; its `0`-component is
`(4/5) ∑ B(n) qⁿ`; and `B` satisfies the `T(p²)` relations
`B(p²n) + (−n/p) p⁴ B(n) + [p² ∣ n] p⁹ B(n/p²) = λ_p B(n)` for every odd prime `p` and every
`n`, with `λ_p = (1/16) ∑_{N(γ) = p} P₄(γiγ̄)`. -/
theorem joint_weight_eleven_halves :
    (∀ g : Mp2Z, mslash 11 (weilRep (latticeModule isEven_cubeLattice)
      (isNondegenerate_latticeModule isEven_cubeLattice)) g cubeThetaVecP4 = cubeThetaVecP4) ∧
    (∀ τ : ℍ, HasSum (fun n : ℕ => 4 / 5 * (B n : ℂ) * cexp (2 * π * I * n * τ))
      (cubeThetaVecP4 τ 0)) ∧
    (∀ p n : ℕ, p.Prime → p ≠ 2 →
      B (p ^ 2 * n) + jacobiSym (-(n : ℤ)) p * (p : ℤ) ^ 4 * B n +
        (if p ^ 2 ∣ n then (p : ℤ) ^ 9 * B (n / p ^ 2) else 0) = lam p * B n) :=
  ⟨cubeThetaVecP4_mslash, hasSum_cube, heckeB_all⟩

/-- **The lift, unconditionally.** The `P₄ ∘ Hopf`-weighted theta vector of `√2 ℤ⁴` is a
vector-valued modular form of weight `10` for `Mp₂(ℤ)`, and its components `0 + h` are
`768 ∑ a(n) qⁿ`, with `a` the Euler product
`(1 − 2^{4−s})⁻¹ ∏_{p odd} (1 − λ_p p^{−s} + p^{9−2s})⁻¹` of the eigenvalues `λ_p` of weight
`11/2`. -/
theorem joint_weight_ten :
    (∀ g : Mp2Z, mslash 20 (weilRep (latticeModule HurwitzTheta.isEven_quatLattice)
      (isNondegenerate_latticeModule HurwitzTheta.isEven_quatLattice)) g
        HurwitzTheta.hurThetaVec = HurwitzTheta.hurThetaVec) ∧
    ∀ τ : ℍ, HasSum (fun n : ℕ ↦ 768 * (ArithmeticFunction.eulerProduct (fun q : Nat.Primes ↦
      ArithmeticFunction.ofPowerSeries q (PowerSeries.invOfUnit
        (TauTrack.heckePoly (ShimuraLift.lamLift lam q) (ShimuraLift.cLift q)) 1)) n : ℂ) *
      cexp (2 * π * I * n * τ))
        (HurwitzTheta.hurThetaVec τ 0 + HurwitzTheta.hurThetaVec τ HurwitzTheta.hClass) :=
  ⟨HurwitzTheta.hurThetaVec_mslash, HurwitzTheta.hasSum_eulerProduct lam heckeRel_P4Z⟩

/-! ### At a prime: the lift coefficient and the two quaternion sums -/

/-- **`A(p) = 12 λ_p`**: the Shimura lift of `∑ B(n) qⁿ` at an odd prime. -/
theorem lift_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ShimuraLift.lift (ShimuraLift.cubeSum ShimuraLift.P4Z) p = 12 * lam p := by
  have h1 := (ShimuraLift.heckeAt_of_rel hp hp2 (heckeRel_P4Z p hp hp2)).first 1
    (Nat.Prime.not_dvd_one hp)
  rw [ShimuraLift.lift_apply, Nat.Prime.divisors hp,
    Finset.sum_pair (Nat.Prime.one_lt hp).ne, Nat.div_one, Nat.div_self hp.pos]
  simp only [one_pow, mul_one, ShimuraLift.cubeSum_P4Z_one] at h1 ⊢
  rw [h1]
  simp
  ring

/-- **Hurwitz is three times Lipschitz at a prime**: over the Hurwitz order,
`∑_{N(γ) = p} P₄(γiγ̄) = 48 λ_p`, three times the Lipschitz sum `16 λ_p`. -/
theorem sum_hur_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ V ∈ HopfCount.hur p, ShimuraLift.P4Z (HopfCount.hopfH V) =
      3 * ∑ γ ∈ lipschitz p, P4 (qact γ (ev 0)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨l, hl⟩ := sixteen_dvd_sum hp2
  have hlam : lam p = l := by rw [lam, hl]; omega
  rw [ShimuraLift.sum_hur_eq_lift ShimuraLift.P4Z_smul hp.pos, lift_prime hp hp2, hl, hlam]
  ring

end TauTrack.S73.JointHecke
