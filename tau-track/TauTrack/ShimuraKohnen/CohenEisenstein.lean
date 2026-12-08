import TauTrack.ShimuraKohnen.ShimuraPlus
import TauTrack.Dedekind.Ramanujan
import TauTrack.Braiding.JacobiFourOne

/-!
# The Eisenstein part: Cohen's relations and `σ_{2k−3}` (P2 stage 5, Eisenstein half)

Cohen's Eisenstein series `H_{k−½} = Σ_N H(k − 1, N)q^N ∈ M⁺_{k−½}(Γ₀(4))` corresponds to
`E_{k,1}` (Eichler–Zagier, Theorem 2.1: `e_{k,1}(n, r) = H(k − 1, 4n − r²)/ζ(3 − 2k)`) and to
`E_{2k−2}` under Shimura's lift. Its coefficients obey Cohen's relation on each square class:

  `H(k − 1, tf²) = H(k − 1, t) · Σ_{d ∣ f} μ(d)(−t/d)d^{k−2}σ_{2k−3}(f/d)`.

This file proves the arithmetic of that statement from the Hecke side, for every coefficient
function in the plus space:

* **`kohnenT_zero`**: `(T(p²)c)(0) = (1 + p^{2k−3})c(0)`. So **`eigen_of_coeff_zero`**: an
  eigenvector of `T(p²)` with `c(0) ≠ 0` has eigenvalue `1 + p^{2k−3}`, the eigenvalue of
  `E_{2k−2}` under `T_p`. The constant term alone selects the Eisenstein eigenvalues.
* **`heckeAF_eisEigen`**: with these eigenvalues the Hecke series of `ShimuraPlus.lean` is
  `σ_{2k−3}`: `Π_p ((1 − p^{−s})(1 − p^{2k−3−s}))⁻¹ = ζ(s)ζ(s − 2k + 3)`.
* **`rayMult_eisEigen_prime_pow`**: the ray multiplier is Cohen's local factor
  `σ_{2k−3}(p^{a+1}) − (−t/p)p^{k−2}σ_{2k−3}(p^a)`.
* **`cohen_relation`**: if `c` is supported on `N ≡ 0, 3 (mod 4)` and Kohnen-eigen with these
  eigenvalues, then `c(tf²) = c(t)·ρ(f)` on every fundamental class, `ρ` multiplicative with
  Cohen's local factors (`cohenMult_one`, `rayMult_eisEigen_prime_pow`).
* **`shimuraLift_eisenstein`**: the lift of every class is `c(t)·σ_{2k−3}`, the coefficients of
  `E_{2k−2}` up to the constant term. **`shimuraLift_of_coeff_zero`**: the same for any common
  eigenvector with `c(0) ≠ 0`.
* **`finrank_jacobiOneCoeffs_eq_dimM`**: `dim J_{k,1} = dim M_{2k−2}(SL₂(ℤ))` for even `k ≥ 4`,
  `k ≠ 6` (from `JacobiFourOne.finrank_jacobiOneCoeffs` and `dimM_add_dimS`, the identity
  `dim M_k + dim S_{k+2} = dim M_{2k−2}`): the dimension count of Eichler–Zagier, Theorem 5.4.

## Construction sheet (what is missing for `J_{k,1} ≅ M⁺_{k−½}` with Eisenstein parts)

* Objects: `E_{k,1}` for every even `k ≥ 4` (the corpus has `E_{4,1}` as the `E₈` root line,
  `JacobiFourOne`, and `E₄ᵃE₆ᵇE_{4,1}`, but not `E_{k,1}` itself); `M⁺_{k−½}(Γ₀(4))` with
  non-cusp forms (the corpus has `PlusCuspForm`).
* Interactions: Hecke stability of the full space `jacobiOneCoeffs k`. For cusp forms it came
  from the Maass lift to Siegel cusp forms (`HeckePlus.kohnenT_mem`); for `E_{k,1}` it needs the
  Maass lift `E_{k,1} ↦ E⁽²⁾_k`, i.e. the Fourier coefficients of the Siegel Eisenstein series
  (S65 F5–F6, `p = 2`), or Eichler–Zagier's direct computation of `T_J(p)` on the Jacobi
  Eisenstein series (EZ §4).
* With stability, `dim J_{k,1} = dim J^cusp_{k,1} + 1` and this file give: the Eisenstein line
  is spanned by a Hecke eigenvector with `c(0) ≠ 0`, it obeys Cohen's relations, and its lift is
  `σ_{2k−3}`. Identifying `c(t)` with `L(2 − k, χ_{−t})/ζ(3 − 2k)` is the remaining analytic
  input (EZ Theorem 2.1; Cohen 1975). `scripts/numerics/shk_cohen_kohnen.py` checks Cohen's
  numbers against the `T(p²)` relations (`k = 3, …, 10`), the `E₈` root-line counts (`k = 4`) and
  the lift `σ_{2k−3}` (`k = 4, 6, 8`), in exact arithmetic.

Classical: H. Cohen, *Math. Ann.* 217 (1975); Eichler–Zagier, *The theory of Jacobi forms*
(1985), Theorems 2.1, 4.5, 5.4; Kohnen, *Math. Ann.* 248 (1980) `[memory]`. No novelty is claimed;
the route is our own (Hecke side → Euler products in `CauchyDirichlet/Bell.lean`). Compare
`Hub/RamanujanEuler.lean` (`cohenAF`, weight `3/2`, `σ₁`), which this extends to `σ_{2k−3}`.
-/

open ArithmeticFunction PowerSeries

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## The constant term selects the Eisenstein eigenvalue -/

/-- **`(T(p²)c)(0) = (1 + p^{2k−3})c(0)`.** -/
theorem kohnenT_zero (k : ℤ) {p : ℕ} (hp : p.Prime) (c : ℤ → ℂ) :
    kohnenT k p c 0 = (1 + (p : ℂ) ^ (2 * k - 3)) * c 0 := by
  rw [kohnenT_of_disc k p c (by norm_num), kohnenRaw, mul_zero, neg_zero,
    kronDisc_of_dvd hp (dvd_zero _), ite_eq_left (dvd_zero _), Int.zero_ediv]
  push_cast
  ring

/-- The eigenvalues of `E_{2k−2}`: `1 + p^{2k−3}`. -/
noncomputable def eisEigen (k : ℤ) (p : ℕ) : ℂ := 1 + (p : ℂ) ^ (2 * k - 3)

/-- **An eigenvector with `c(0) ≠ 0` has the Eisenstein eigenvalue.** -/
theorem eigen_of_coeff_zero {k : ℤ} {p : ℕ} (hp : p.Prime) {c : ℤ → ℂ} {l : ℂ}
    (h : kohnenT k p c = l • c) (h0 : c 0 ≠ 0) : l = eisEigen k p := by
  have h' := congrFun h 0
  rw [kohnenT_zero k hp, Pi.smul_apply, smul_eq_mul] at h'
  exact (mul_right_cancel₀ h0 h').symm

/-! ## The Hecke series is `σ_{2k−3}` -/

theorem heckeLocal_eisEigen (k : ℤ) (p : ℕ) :
    heckeLocal k (eisEigen k) p =
      (1 - C (1 : ℂ) * X) * (1 - C ((p : ℂ) ^ (2 * k - 3)) * X) := by
  simp only [heckeLocal, heckePoly, eisEigen, map_add, map_one, one_mul]
  ring

theorem invOfUnit_heckeLocal_eisEigen (k : ℤ) (p : ℕ) :
    invOfUnit (heckeLocal k (eisEigen k) p) 1 =
      TauTrack.geomSeries 1 * TauTrack.geomSeries ((p : ℂ) ^ (2 * k - 3)) := by
  set q := (p : ℂ) ^ (2 * k - 3)
  set G := TauTrack.geomSeries 1 * TauTrack.geomSeries q
  have h1 : G * heckeLocal k (eisEigen k) p = 1 := by
    rw [heckeLocal_eisEigen]
    calc G * ((1 - C (1 : ℂ) * X) * (1 - C q * X))
        = (TauTrack.geomSeries 1 * (1 - C (1 : ℂ) * X)) *
            (TauTrack.geomSeries q * (1 - C q * X)) := by ring
      _ = 1 := by rw [TauTrack.geomSeries_mul, TauTrack.geomSeries_mul, one_mul]
  calc invOfUnit (heckeLocal k (eisEigen k) p) 1
      = G * heckeLocal k (eisEigen k) p * invOfUnit (heckeLocal k (eisEigen k) p) 1 := by
        rw [h1, one_mul]
    _ = G := by
        rw [mul_assoc, mul_invOfUnit _ _ (by rw [constantCoeff_heckeLocal]; simp), mul_one]

/-- **The Eisenstein Hecke series is `σ_{2k−3}`.** -/
theorem heckeAF_eisEigen {k : ℕ} (hk : 2 ≤ k) :
    heckeAF k (eisEigen k) = sigmaC ((2 * k - 3 : ℕ) : ℂ) := by
  refine eq_of_bell_eq (isMultiplicative_heckeAF _ _) (isMultiplicative_sigmaC _) fun p hp ↦ ?_
  have e : 2 * (k : ℤ) - 3 = ((2 * k - 3 : ℕ) : ℤ) := by omega
  rw [heckeAF, bell_eulerOf (fun _ ↦ constantCoeff_invOfUnit_one _) hp,
    invOfUnit_heckeLocal_eisEigen, sigmaC, bell_mul hp, bell_zeta hp, bell_powC hp, e,
    zpow_natCast, Complex.cpow_natCast]

/-- **Cohen's local factor**: `ρ(p^{a+1}) = σ_{2k−3}(p^{a+1}) − (−t/p)p^{k−2}σ_{2k−3}(p^a)`. -/
theorem rayMult_eisEigen_prime_pow {k : ℕ} (hk : 2 ≤ k) (t : ℤ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    rayMult k t (eisEigen k) (p ^ (a + 1)) =
      sigmaC ((2 * k - 3 : ℕ) : ℂ) (p ^ (a + 1)) -
        rayChar t p * (p : ℂ) ^ ((k : ℤ) - 2) * sigmaC ((2 * k - 3 : ℕ) : ℂ) (p ^ a) := by
  set S := sigmaC ((2 * k - 3 : ℕ) : ℂ)
  have hb : bell p (rayMult k t (eisEigen k)) = twistPoly k t p * bell p S := by
    rw [bell_rayMult _ _ _ hp, show S = heckeAF k (eisEigen k) from (heckeAF_eisEigen hk).symm,
      heckeAF,
      bell_eulerOf (fun _ ↦ constantCoeff_invOfUnit_one _) hp]
  rw [← coeff_bell p _ (a + 1), hb, ← coeff_bell p S (a + 1), ← coeff_bell p S a, twistPoly,
    sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

theorem cohenMult_one (k t : ℤ) : rayMult k t (eisEigen k) 1 = 1 :=
  (isMultiplicative_rayMult k t _).map_one

/-! ## Cohen's relation and the lift `σ_{2k−3}` -/

/-- **Cohen's relation on a square class**: `c(tf²) = c(t)·ρ(f)` with `ρ` multiplicative and
Cohen's local factors, for `c` Kohnen-eigen with the eigenvalues `1 + p^{2k−3}`. -/
theorem cohen_relation {k : ℕ} {t : ℤ} (ht : PlusFundamental t) {c : ℤ → ℂ}
    (hc : DiscSupported c) (hK : ∀ p : ℕ, p.Prime → KohnenEigen p k c (eisEigen k p)) {f : ℕ}
    (hf : f ≠ 0) : c (t * (f : ℤ) ^ 2) = c t * rayMult k t (eisEigen k) f :=
  ray_eq ht hc hK f hf

/-- **The Shimura lift of the Eisenstein eigenvalues is `σ_{2k−3}`**: `A_t = c(t)·σ_{2k−3}`. -/
theorem shimuraLift_eisenstein {k : ℕ} (hk : 2 ≤ k) {t : ℤ} (ht : PlusFundamental t)
    {c : ℤ → ℂ} (hc : DiscSupported c)
    (hK : ∀ p : ℕ, p.Prime → KohnenEigen p k c (eisEigen k p)) (n : ℕ) :
    shimuraLift k c t n = c t * sigmaC ((2 * k - 3 : ℕ) : ℂ) n := by
  rw [shimuraLift_eq ht hc hK, heckeAF_eisEigen hk]

/-- **A common eigenvector with `c(0) ≠ 0` lifts to `σ_{2k−3}`** on every fundamental class. -/
theorem shimuraLift_of_coeff_zero {k : ℕ} (hk : 2 ≤ k) {c : ℤ → ℂ} (hc : DiscSupported c)
    (h0 : c 0 ≠ 0) {lam : ℕ → ℂ} (hlam : ∀ p : ℕ, p.Prime → kohnenT k p c = lam p • c)
    {t : ℤ} (ht : PlusFundamental t) (n : ℕ) :
    shimuraLift k c t n = c t * sigmaC ((2 * k - 3 : ℕ) : ℂ) n := by
  refine shimuraLift_eisenstein hk ht hc (fun p hp ↦ (kohnenEigen_iff hc _).mpr ?_) n
  rw [← eigen_of_coeff_zero hp (hlam p hp) h0]
  exact hlam p hp

/-! ## Dimensions -/

/-- `dim M_k + dim S_{k+2} = dim M_{2k−2}` for even `k ≥ 4`. -/
theorem dimM_add_dimS {k : ℕ} (hk : Even k) (h4 : 4 ≤ k) :
    levelOneDimM k + levelOneDimS (k + 2) = levelOneDimM (2 * k - 2) := by
  obtain ⟨j, rfl⟩ := hk
  simp only [levelOneDimS, levelOneDimM]
  split_ifs <;> omega

/-- **`dim J_{k,1} = dim M_{2k−2}(SL₂(ℤ))`** for even `k ≥ 4`, `k ≠ 6`, on coefficient
functions. -/
theorem finrank_jacobiOneCoeffs_eq_dimM {k : ℕ} (hk : Even k) (h4 : 4 ≤ k) (h6 : k ≠ 6) :
    Module.finrank ℂ (Braiding.JacobiFourOne.jacobiOneCoeffs k) = levelOneDimM (2 * k - 2) := by
  rw [Braiding.JacobiFourOne.finrank_jacobiOneCoeffs hk h4 h6, dimM_add_dimS hk h4]

end TauTrack.ShimuraKohnen
