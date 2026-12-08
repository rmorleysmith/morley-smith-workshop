import TauTrack.S73.PallCount
import TauTrack.S73.RayEuler
import TauTrack.Braiding.ShimuraRay

/-!
# The rays of `r₃`, unconditionally (S77, 7 Dec 2026)

`S73/RayEuler.lean` and `Braiding/ShimuraRay.lean` prove the ray identities of `θ³` from
Hurwitz's recursion at every odd prime,

  `r₃(p²n) = (p + 1 − (−n/p)) r₃(n) − p r₃(n/p²)`,

taken there as a named input (`RayEuler.HurwitzRec`, `ShimuraRay.HeckeRelW 0 r3 p (p + 1)`).
S73's `PallCount.hurwitzRecAt_prime` proves the recursion for every odd prime from Pall's
neighbour count. This file feeds the theorem into the hypothesis.

* `hurwitzRec_r3`: **Hurwitz's recursion for `r₃` at every odd prime** (S73's `r3` over `ℕ`).
* `ray_eq_r3`: **`r₃(n₀m²) = r₃(n₀)·rayFactor n₀ m` for every odd `m`**, `n₀` free of odd squares.
* `LSeries_ray_r3`: for `Re s > 2`,
  **`∑_{m odd} r₃(n₀m²) m^{−s} = r₃(n₀)(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ)`**.
* `LSeries_ray_one_r3`, `ray_one_shell_series_r3`: the ray of `n₀ = 1` is
  `rayOne 6 s = 6(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ₄)`, and in the shell variable `m²`
  it is `rayOne 6 (2s)`.
* `r3_eq_r3`: the bridge between the two definitions, `ShimuraRay.r3 n = LatticeShells.r3 n`
  (both count `y ∈ ℤ³` with `|y|² = n`; `shell3_eq_shell` as in `S73/JointHecke.lean`, restated
  here to keep this file's imports small).
* `heckeRelW_r3`: the `T(p²)` relation of weight `3/2` with eigenvalue `p + 1` at every odd prime.
* `r3_ray_uncond`, `twLift_r3`: **`r₃(tm²) = r₃(t)·((μχ_t) ⋆ a)(m)` for every `m ≥ 1`** and the
  twisted lift `A_t = r₃(t)·a`, with `∑ a(m)m^{−s} = (1 − 2^{1−s})ζ(s)ζ(s − 1)`, for every `t`
  free of odd squares.

Classical: Hurwitz (1907) for the recursion `[memory]`; Venkov (1929) and Pall (1940) for its
quaternion proof `[memory]`; Shimura (1973) and Cohen (1975) for `θ³` as a Cohen–Eisenstein
series and its rays `[memory]`. No novelty is claimed.
-/

open ArithmeticFunction

namespace TauTrack.Braiding.RayUnconditional

open TauTrack.S73 TauTrack.Braiding.ShimuraRay

/-- **Hurwitz's recursion for `r₃` at every odd prime** (`PallCount.hurwitzRecAt_prime`), in the
form of the named input `RayEuler.HurwitzRec`. -/
theorem hurwitzRec_r3 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    RayEuler.HurwitzRec (fun n ↦ (LatticeShells.r3 n : ℤ)) p := by
  have : Fact p.Prime := ⟨hp⟩
  exact fun n ↦ PallCount.hurwitzRecAt_prime hp2 n

/-! ### The rays of `S73/RayEuler.lean` -/

/-- **The ray of `r₃`**: `r₃(n₀m²) = r₃(n₀)·rayFactor n₀ m` for every odd `m`, for every `n₀`
with no odd square factor. -/
theorem ray_eq_r3 {n₀ : ℕ} (hn₀ : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ n₀) {m : ℕ} (hm : Odd m) :
    (LatticeShells.r3 (n₀ * m ^ 2) : ℤ) = LatticeShells.r3 n₀ * RayEuler.rayFactor n₀ m :=
  RayEuler.ray_eq (r := fun n ↦ (LatticeShells.r3 n : ℤ)) hurwitzRec_r3 hn₀ m hm

/-- **The ray `L`-series of `r₃`**: for `Re s > 2`,
`∑_{m odd} r₃(n₀m²) m^{−s} = r₃(n₀)(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ)`. -/
theorem LSeries_ray_r3 {n₀ : ℕ} (hn₀ : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ n₀) {s : ℂ}
    (hs : 2 < s.re) :
    LSeries (fun m ↦ ((if Odd m then (LatticeShells.r3 (n₀ * m ^ 2) : ℤ) else 0 : ℤ) : ℂ)) s =
      (LatticeShells.r3 n₀ : ℤ) * ((1 - 2 ^ (-s)) * riemannZeta s) *
        ((1 - 2 ^ (1 - s)) * riemannZeta (s - 1)) /
        LSeries (fun n ↦ ((RayEuler.rayChar n₀ n : ℤ) : ℂ)) s :=
  RayEuler.LSeries_ray (r := fun n ↦ (LatticeShells.r3 n : ℤ)) hurwitzRec_r3 hn₀ hs

/-- **The ray of `n₀ = 1`**: for `Re s > 2`, `∑_{m odd} r₃(m²) m^{−s} = rayOne 6 s`, the
continuation `6(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ₄)`. -/
theorem LSeries_ray_one_r3 {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun m ↦ ((if Odd m then (LatticeShells.r3 (m ^ 2) : ℤ) else 0 : ℤ) : ℂ)) s =
      RayEuler.rayOne 6 s := by
  have h := RayEuler.LSeries_ray_one (r := fun n ↦ (LatticeShells.r3 n : ℤ)) hurwitzRec_r3 hs
  rw [h, RayEuler.r3_values.1]
  norm_num

/-- **The shell variable**: for `Re s > 1`, `∑_{m odd} r₃(m²) (m²)^{−s} = rayOne 6 (2s)`. -/
theorem ray_one_shell_series_r3 {s : ℂ} (hs : 1 < s.re) :
    ∑' m : ℕ, ((if Odd m then (LatticeShells.r3 (m ^ 2) : ℤ) else 0 : ℤ) : ℂ) *
        ((m ^ 2 : ℕ) : ℂ) ^ (-s) = RayEuler.rayOne 6 (2 * s) := by
  have h := RayEuler.ray_one_shell_series (r := fun n ↦ (LatticeShells.r3 n : ℤ))
    hurwitzRec_r3 hs
  rw [h, RayEuler.r3_values.1]
  norm_num

/-! ### The rays of `Braiding/ShimuraRay.lean` -/

/-- The two shells of `ℤ³` agree (as `S73.JointHecke.shell3_eq_shell`). -/
theorem shell3_eq_shell (m : ℕ) : HopfCount.shell3 m = LatticeShells.shell m := by
  ext y
  rw [HopfCount.mem_shell3, LatticeShells.mem_shell_iff, ← Nat.cast_inj (R := ℤ),
    QuaternionNeighbours.normSq_cast, Fin.sum_univ_three]

/-- **The two `r₃` agree**: `ShimuraRay.r3 n = cubeSum 1 n` is S73's `LatticeShells.r3 n`. -/
theorem r3_eq_r3 (n : ℕ) : ShimuraRay.r3 n = (LatticeShells.r3 n : ℤ) := by
  rw [ShimuraRay.r3, ShimuraLift.cubeSum, shell3_eq_shell, Finset.sum_const,
    nsmul_eq_mul, mul_one, LatticeShells.r3]

/-- **The `T(p²)` relation of weight `3/2`** at every odd prime, eigenvalue `p + 1`. -/
theorem heckeRelW_r3 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    HeckeRelW 0 ShimuraRay.r3 p (p + 1) := by
  rw [heckeRelW_zero_iff]
  intro n
  simp only [r3_eq_r3]
  exact hurwitzRec_r3 p hp hp2 n

/-- **The ray of `r₃` on every square class**: for `t` with no odd square factor and `m ≥ 1`,
`r₃(tm²) = r₃(t)·((μχ_t) ⋆ a)(m)`, `∑ a(m)m^{−s} = (1 − 2^{1−s})ζ(s)ζ(s − 1)`. -/
theorem r3_ray_uncond {t : ℕ} (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) {m : ℕ} (hm : m ≠ 0) :
    ShimuraRay.r3 (t * m ^ 2) =
      ShimuraRay.r3 t * (twInv 0 t * heckeEuler (lamW 1 fun p ↦ p + 1) (cW 0)) m :=
  r3_ray heckeRelW_r3 ht hm

/-- **The twisted lift of `r₃`**: `A_t(n) = ∑_{d ∣ n} χ_t(d) r₃(tn²/d²) = r₃(t) a(n)`. -/
theorem twLift_r3 {t : ℕ} (ht : ∀ p, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ t) (n : ℕ) :
    twLift 0 ShimuraRay.r3 t n = ShimuraRay.r3 t * heckeEuler (lamW 1 fun p ↦ p + 1) (cW 0) n :=
  twLift_eq_of_heckeRelW 0 ShimuraRay.r3 t 1 (fun p ↦ p + 1)
    (fun n ↦ cubeSum_four_mul_of (F := fun _ ↦ 1) (c := 1) (fun _ ↦ (one_mul 1).symm) n)
    heckeRelW_r3 ht n

end TauTrack.Braiding.RayUnconditional
