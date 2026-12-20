module

public import TauTrack.ShimuraKohnen.HeckePlus
public import TauTrack.CauchyDirichlet.Bell

/-!
# Shimura's correspondence in Kohnen's plus space, on coefficients (P2 stage 5 (c), formal part)

Let `h = Σ c(N)q^N ∈ S⁺_{k−½}(Γ₀(4))` be an eigenform of Kohnen's `T(p²)` for every prime `p`
(`HeckePlus.lean`), with eigenvalues `λ_p`. Fix a fundamental discriminant `−t` of the plus space
(`PlusFundamental t`: `p² ∤ t` at odd `p`, and `t/4 ≡ 1, 2 (mod 4)` if `4 ∣ t`). Shimura's lift of
the square class `t·□` in Kohnen's normalisation is

  `A_t(n) = Σ_{d ∣ n} (−t/d) d^{k−2} c(t n²/d²)`   (`shimuraLift k c t = twistAF k t * rayAF c t`),

with `(−t/·)` the Kronecker symbol (`kronDisc` at primes, extended completely multiplicatively).
This file proves, at every prime including `p = 2`:

* **`ray_local`**: along the powers of `p` in the class, `c(t m²p^{2j}) = c(t m²)·ρ_p(j)` for
  `p ∤ m`, where `Σ_j ρ_p(j)X^j = (1 − (−t/p)p^{k−2}X)/(1 − λ_pX + p^{2k−3}X²)`. At `p = 2` the
  plus-space support does the work that `p² ∤ t` does at odd `p`.
* **`ray_eq`**: `c(t n²) = c(t)·ρ(n)` for every `n ≥ 1`, with `ρ = rayMult` the Euler product of
  these local factors.
* **`shimuraLift_eq`**: **`A_t = c(t) · λ`**, where `λ = heckeAF k lam` is the Euler product of
  `1/(1 − λ_pX + p^{2k−3}X²)`: the formal Shimura correspondence. By
  **`heckeAF_prime`**, **`heckeAF_rec`**: `λ(p) = λ_p` and
  `λ(p^{e+2}) = λ_p λ(p^{e+1}) − p^{2k−3} λ(p^e)`, the Hecke recursion of weight `2k − 2` and
  level one. **`shimuraLift_independent`**: `c(t′)A_t = c(t)A_{t′}`.
* **`shimuraLift_apply`**, **`twistAF_prime_pow`**: the lift is the classical sum.
* **`shimura_plusCuspForm`**: the statement for `h ∈ S⁺_{k−½}(Γ₀(4))` with its `T(p²)`-eigenvalues.
* **`shimura_phiTen`**, `shimura_phiTwelve`, `shimura_phiFourteen`: in weights `k = 10, 12, 14`
  (where `S⁺_{k−½}` is a line), the lift of the class `3·□` of the generator is a multiplicative
  function with `λ(p) = c(3p²) + (−3/p)p^{k−2}` and the weight-`2k − 2` Hecke recursion.

## What is not here, and the routes

Missing is the analytic half: that `Σ λ(n)qⁿ` is the `q`-expansion of an element of
`S_{2k−2}(SL₂(ℤ))`. With it, every Hecke eigenform of the plus space has an eigenform of weight
`2k − 2` with the same eigenvalues, and the lift is that eigenform times `c(t)`. The classical
routes, and what each needs from the corpus:

* **Shimura's original route** (Hecke–Weil converse theorem). At level one Hecke's converse theorem
  suffices: no twists. Needs the functional equation of `Σ c(tn²)n^{−s}`, which Shimura gets from a
  Rankin–Selberg integral of `h` against `θ(tτ)` and an Eisenstein series of weight `k − 1` on
  `Γ₀(4t)` with character; plus Hecke's converse theorem itself. The corpus has Rankin–Selberg
  unfolding at level one (`RankinSelberg/`) and Mathlib has Mellin transforms. Absent (8 Dec 2026:
  octo query, grep of Mathlib, TauCeti, `TauTrack/` and morley-smith-formal `origin/main` for
  `converse theorem`, `heckeConverse`, and of `Mathlib/NumberTheory/ModularForms` for
  `DirichletCharacter`): Hecke's converse theorem (the only hit is the `PSL₂(ℤ)` presentation in
  `Cohomology/PeriodCocycleIff.lean`, for cocycles) and Eisenstein series with character.
* **Niwa–Shintani theta lift**. `f(z) = ∫_{Γ₀(4)\ℍ} h(τ) \overline{Θ(τ, z)} v^{k−½} dμ` with `Θ` the
  Siegel theta function of the lattice of trace-zero matrices (signature `(2, 1)`) weighted by
  `(az² + bz + c)^{k−1}`-type polynomials. Modularity in `z` is invariance of the lattice, so it is
  immediate; the coefficients come from unfolding. Needs indefinite theta series with Siegel
  majorants (the corpus has definite lattice thetas, harmonic thetas and TauCeti's Weil
  representation; `Braiding/RankOnePlus.lean` already reads the plus space as vector-valued forms
  for the Weil representation of `⟨−2⟩`, Borcherds' input), the Petersson integral over `Γ₀(4)`
  with convergence from the cusp conditions (stage 2's `normSlashSq`), and unfolding.
* **Zagier's kernel** `Ω(τ, z) = Σ_{D>0} D^{k−½} f_{k,D}(z) q^D` with `f_{k,D} = Σ_{b²−4ac=D}
  (az² + bz + c)^{−k}` (Kohnen–Zagier 1981). Modular in both variables; the Shimura lift is the
  Petersson product with `Ω`. Needs the hyperbolic Poincaré-type series `f_{k,D}` (not in the
  corpus) and their Fourier expansion. Their period polynomials (Kohnen–Zagier 1984) would land
  in the corpus's cocycle description of period polynomials (`Cohomology/PeriodCocycleIff.lean`).
* **Our route**: the formal part (this file, the Hecke stability of `HeckePlus.lean` through the
  Maass lift, the commuting family and common eigenforms) is in Lean. The analytic input enters
  once, as the modularity of `Σ λ(n)qⁿ`. Recommended: the Niwa–Shintani lift in Borcherds' form for
  the lattice `A₁ ⊕ U`, since its theta function is a vector-valued form for the same Weil
  representation the corpus already uses for the plus space (`RankOnePlus.lean`), and modularity
  comes for free; the work is the unfolding.

Classical: Shimura, *Ann. of Math.* 97 (1973); Kohnen, *Math. Ann.* 248 (1980), Theorem 1 and the
plus-space form of the lift `[memory]`; the ray identity is Shimura's lemma on the coefficients
`c(tn²)` of an eigenform. No novelty is claimed. Compared with `Braiding/ShimuraRay.lean` (forms on
`Γ₀(4)`, `b(4n) = λ₂b(n)` at `2`), this is Kohnen's normalisation: `T(4)` with the Kronecker symbol
`(−t/2)`, over `ℂ`. The Euler products are built on `TauTrack.CauchyDirichlet.Bell`.
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Fundamental classes and local factors -/

/-- `−t` is a fundamental discriminant of the plus space: `t > 0`, `t ≡ 0, 3 (mod 4)`, no odd
square divides `t`, and if `4 ∣ t` then `t/4 ≡ 1, 2 (mod 4)`. -/
def PlusFundamental (t : ℤ) : Prop :=
  0 < t ∧ (t % 4 = 0 ∨ t % 4 = 3) ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ^ 2 ∣ t → p = 2 ∧ (t / 4 % 4 = 1 ∨ t / 4 % 4 = 2)

theorem plusFundamental_three : PlusFundamental 3 := by
  refine ⟨by norm_num, by norm_num, fun p hp h ↦ ?_⟩
  have := Int.le_of_dvd (by norm_num) h
  have : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  omega

theorem plusFundamental_four : PlusFundamental 4 := by
  refine ⟨by norm_num, by norm_num, fun p hp h ↦ ?_⟩
  have h2 : (p : ℤ) ∣ 2 := by
    have h4 : (p : ℤ) ^ 2 ∣ 2 ^ 2 := by norm_num; exact h
    exact (Int.pow_dvd_pow_iff (by norm_num)).mp h4
  have : p ∣ 2 := by exact_mod_cast h2
  exact ⟨(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this, by norm_num⟩

/-- The character of the class `t·□` at `p`: `(−t/p)`. -/
def rayChar (t : ℤ) (p : ℕ) : ℂ := (kronDisc (-t) p : ℂ)

/-- `1 − (−t/p)p^{k−2}X`. -/
noncomputable def twistPoly (k t : ℤ) (p : ℕ) : ℂ⟦X⟧ :=
  1 - C (rayChar t p * (p : ℂ) ^ (k - 2)) * X

/-- `1 − λ_pX + p^{2k−3}X²`, the Hecke polynomial of weight `2k − 2` at level one. -/
noncomputable def heckeLocal (k : ℤ) (lam : ℕ → ℂ) (p : ℕ) : ℂ⟦X⟧ :=
  heckePoly (lam p) ((p : ℂ) ^ (2 * k - 3))

theorem constantCoeff_twistPoly (k t : ℤ) (p : ℕ) : constantCoeff (twistPoly k t p) = 1 := by
  simp [twistPoly]

theorem constantCoeff_heckeLocal (k : ℤ) (lam : ℕ → ℂ) (p : ℕ) :
    constantCoeff (heckeLocal k lam p) = 1 := by
  simp [heckeLocal, heckePoly]

theorem constantCoeff_invOfUnit_one (F : ℂ⟦X⟧) : constantCoeff (invOfUnit F 1) = 1 := by
  simp

/-- The Euler product with local factors `F p`. -/
noncomputable def eulerOf (F : ℕ → ℂ⟦X⟧) : ArithmeticFunction ℂ :=
  eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (F q)

theorem bell_eulerOf {F : ℕ → ℂ⟦X⟧} (hF : ∀ q, constantCoeff (F q) = 1) {p : ℕ}
    (hp : p.Prime) : bell p (eulerOf F) = F p :=
  bell_eulerProduct (fun q : Nat.Primes ↦ F q) (fun q ↦ hF q) ⟨p, hp⟩

theorem isMultiplicative_eulerOf {F : ℕ → ℂ⟦X⟧} (hF : ∀ q, constantCoeff (F q) = 1) :
    (eulerOf F).IsMultiplicative :=
  isMultiplicative_eulerProduct_ofPowerSeries (fun q : Nat.Primes ↦ F q) fun q ↦ hF q

/-- The twist `d ↦ (−t/d)d^{k−2}`, the coefficients of `L(s − k + 2, χ_{−t})`. -/
noncomputable def twistAF (k t : ℤ) : ArithmeticFunction ℂ :=
  eulerOf fun q ↦ invOfUnit (twistPoly k t q) 1

/-- The level-one Hecke series of weight `2k − 2` with eigenvalues `λ_p`:
`Π_p (1 − λ_pp^{−s} + p^{2k−3−2s})⁻¹`. -/
noncomputable def heckeAF (k : ℤ) (lam : ℕ → ℂ) : ArithmeticFunction ℂ :=
  eulerOf fun q ↦ invOfUnit (heckeLocal k lam q) 1

/-- The ray multiplier: local factors `(1 − (−t/p)p^{k−2}X)/(1 − λ_pX + p^{2k−3}X²)`. -/
noncomputable def rayMult (k t : ℤ) (lam : ℕ → ℂ) : ArithmeticFunction ℂ :=
  eulerOf fun q ↦ twistPoly k t q * invOfUnit (heckeLocal k lam q) 1

theorem constantCoeff_rayLocal (k t : ℤ) (lam : ℕ → ℂ) (q : ℕ) :
    constantCoeff (twistPoly k t q * invOfUnit (heckeLocal k lam q) 1) = 1 := by
  rw [map_mul, constantCoeff_twistPoly, constantCoeff_invOfUnit_one, one_mul]

/-- The square class `t·□`: `n ↦ c(tn²)`. -/
def rayAF (c : ℤ → ℂ) (t : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else c (t * (n : ℤ) ^ 2), by simp⟩

theorem rayAF_apply {c : ℤ → ℂ} {t : ℤ} {n : ℕ} (hn : n ≠ 0) :
    rayAF c t n = c (t * (n : ℤ) ^ 2) := by
  simp [rayAF, hn]

/-- **Shimura's lift** of the class `t·□`, `A_t = (−t/·)(·)^{k−2} ⋆ c(t·²)`. -/
noncomputable def shimuraLift (k : ℤ) (c : ℤ → ℂ) (t : ℤ) : ArithmeticFunction ℂ :=
  twistAF k t * rayAF c t

/-! ## The local recursion -/

theorem coeff_twistPoly (k t : ℤ) (p n : ℕ) :
    coeff n (twistPoly k t p) =
      (if n = 0 then 1 else 0) - (if n = 1 then rayChar t p * (p : ℂ) ^ (k - 2) else 0) := by
  rw [twistPoly, map_sub, coeff_one, ← pow_one X, coeff_C_mul_X_pow]

/-- The coefficients of `(1 − aX)/(1 − λX + c′X²)`: `1`, `λ − a`, and the two-term recursion. -/
theorem coeff_rayLocal (k t : ℤ) (lam : ℕ → ℂ) (p : ℕ) :
    let F := twistPoly k t p * invOfUnit (heckeLocal k lam p) 1
    coeff 0 F = 1 ∧ coeff 1 F = lam p - rayChar t p * (p : ℂ) ^ (k - 2) ∧
      ∀ j, coeff (j + 2) F = lam p * coeff (j + 1) F - (p : ℂ) ^ (2 * k - 3) * coeff j F := by
  intro F
  have hFH : F * heckePoly (lam p) ((p : ℂ) ^ (2 * k - 3)) = twistPoly k t p := by
    have h := invOfUnit_mul (heckeLocal k lam p) 1 (by rw [constantCoeff_heckeLocal]; simp)
    rw [heckeLocal] at h
    simp only [F, heckeLocal]
    rw [mul_assoc, h, mul_one]
  have hn := fun n ↦ congrArg (coeff n) hFH
  simp only [coeff_mul_heckePoly, coeff_twistPoly] at hn
  have h0 := hn 0
  have h1 := hn 1
  rw [ite_eq_right (by omega : ¬ 1 ≤ 0), ite_eq_right (by omega : ¬ 2 ≤ 0), ite_eq_left rfl,
    ite_eq_right (by omega : ¬ (0 : ℕ) = 1)] at h0
  rw [ite_eq_left (le_refl 1), ite_eq_right (by omega : ¬ 2 ≤ 1),
    ite_eq_right (by omega : ¬ (1 : ℕ) = 0),
    ite_eq_left rfl, Nat.sub_self] at h1
  have h0' : coeff 0 F = 1 := by linear_combination h0
  refine ⟨h0', ?_, fun j ↦ ?_⟩
  · rw [h0'] at h1
    linear_combination h1
  · have h2 := hn (j + 2)
    rw [ite_eq_left (by omega : 1 ≤ j + 2), ite_eq_left (by omega : 2 ≤ j + 2),
      ite_eq_right (by omega : ¬ j + 2 = 0), ite_eq_right (by omega : ¬ j + 2 = 1),
      show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega] at h2
    linear_combination h2

theorem disc_mul_sq_int {t : ℤ} (ht : t % 4 = 0 ∨ t % 4 = 3) (s : ℤ) :
    (t * s ^ 2) % 4 = 0 ∨ (t * s ^ 2) % 4 = 3 := by
  rw [Int.mul_emod]
  rcases sq_mod_four s with h | h <;> rw [h] <;> omega

/-- In a fundamental class, `c(tm²/p²) = 0` whenever `p ∤ m`: for odd `p`, `p² ∤ tm²`; at `p = 2`,
`tm²/4 ≡ t/4 ≡ 1, 2 (mod 4)` lies outside the plus space. -/
theorem coeff_div_sq_eq_zero {t : ℤ} (ht : PlusFundamental t) {c : ℤ → ℂ} (hc : DiscSupported c)
    {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (h : (p : ℤ) ^ 2 ∣ t * (m : ℤ) ^ 2) :
    c (t * (m : ℤ) ^ 2 / (p : ℤ) ^ 2) = 0 := by
  have hcop : IsCoprime ((p : ℤ) ^ 2) ((m : ℤ) ^ 2) :=
    (Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)).pow
  have ht2 : (p : ℤ) ^ 2 ∣ t := hcop.dvd_of_dvd_mul_right h
  obtain ⟨rfl, ht4⟩ := ht.2.2 p hp ht2
  obtain ⟨u, hu⟩ : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨s, hs⟩ := ht2
  have hm2 : ((m : ℤ) ^ 2) % 4 = 1 := by
    have e : (m : ℤ) ^ 2 = 1 + 4 * ((u : ℤ) ^ 2 + u) := by rw [hu]; push_cast; ring
    rw [e, Int.add_mul_emod_self_left]; norm_num
  have e1 : t * (m : ℤ) ^ 2 / ((2 : ℕ) : ℤ) ^ 2 = s * (m : ℤ) ^ 2 := by
    rw [hs, mul_assoc, Int.mul_ediv_cancel_left _ (by norm_num)]
  have e2 : t / 4 = s := by rw [hs]; norm_num
  rw [e1]
  apply hc
  rw [Int.mul_emod, hm2, ← e2]
  omega

/-- **The ray along one prime.** For `p ∤ m`: `c(t(mp^j)²) = c(tm²)·ρ_p(j)`, with `ρ_p(j)` the
coefficients of `(1 − (−t/p)p^{k−2}X)/(1 − λ_pX + p^{2k−3}X²)`. -/
theorem ray_local {k t : ℤ} (ht : PlusFundamental t) {c : ℤ → ℂ} (hc : DiscSupported c)
    {lam : ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hK : KohnenEigen p k c (lam p)) {m : ℕ}
    (hm : ¬ p ∣ m) (j : ℕ) :
    c (t * ((m * p ^ j : ℕ) : ℤ) ^ 2) =
      c (t * (m : ℤ) ^ 2) * coeff j (twistPoly k t p * invOfUnit (heckeLocal k lam p) 1) := by
  obtain ⟨hF0, hF1, hF2⟩ := coeff_rayLocal k t lam p
  set F := twistPoly k t p * invOfUnit (heckeLocal k lam p) 1
  set x : ℕ → ℂ := fun j ↦ c (t * ((m * p ^ j : ℕ) : ℤ) ^ 2) with hx
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have hx0 : x 0 = c (t * (m : ℤ) ^ 2) := by simp [hx]
  -- the first step: `N = tm²`
  have hx1 : x 1 = (lam p - rayChar t p * (p : ℂ) ^ (k - 2)) * x 0 := by
    have h := hK (t * (m : ℤ) ^ 2) (disc_mul_sq_int ht.2.1 _)
    have e1 : (p : ℤ) ^ 2 * (t * (m : ℤ) ^ 2) = t * ((m * p ^ 1 : ℕ) : ℤ) ^ 2 := by
      push_cast; ring
    have e2 : kronDisc (-(t * (m : ℤ) ^ 2)) p = kronDisc (-t) p := by
      rw [show -(t * (m : ℤ) ^ 2) = -t * (m : ℤ) ^ 2 by ring]
      exact kronDisc_mul_sq hp (-t) ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
    have e3 : (if (p : ℤ) ^ 2 ∣ t * (m : ℤ) ^ 2 then c (t * (m : ℤ) ^ 2 / (p : ℤ) ^ 2) else 0) =
        0 := by
      split_ifs with hd
      · exact coeff_div_sq_eq_zero ht hc hp hm hd
      · rfl
    rw [e1, e2, e3, mul_zero, add_zero] at h
    rw [hx0]
    simp only [hx, rayChar]
    linear_combination h
  -- the later steps: `N = t(mp^{j+1})²`
  have hx2 : ∀ j, x (j + 2) = lam p * x (j + 1) - (p : ℂ) ^ (2 * k - 3) * x j := by
    intro j
    have h := hK (t * ((m * p ^ (j + 1) : ℕ) : ℤ) ^ 2) (disc_mul_sq_int ht.2.1 _)
    have e1 : (p : ℤ) ^ 2 * (t * ((m * p ^ (j + 1) : ℕ) : ℤ) ^ 2) =
        t * ((m * p ^ (j + 2) : ℕ) : ℤ) ^ 2 := by push_cast; ring
    have e0 : t * ((m * p ^ (j + 1) : ℕ) : ℤ) ^ 2 =
        (p : ℤ) ^ 2 * (t * ((m * p ^ j : ℕ) : ℤ) ^ 2) := by push_cast; ring
    have e2 : kronDisc (-(t * ((m * p ^ (j + 1) : ℕ) : ℤ) ^ 2)) p = 0 := by
      apply kronDisc_of_dvd hp
      rw [e0]
      exact Dvd.dvd.neg_right (dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _)
    have hd : (p : ℤ) ^ 2 ∣ t * ((m * p ^ (j + 1) : ℕ) : ℤ) ^ 2 := ⟨_, e0⟩
    have ediv : t * ((m * p ^ (j + 1) : ℕ) : ℤ) ^ 2 / (p : ℤ) ^ 2 =
        t * ((m * p ^ j : ℕ) : ℤ) ^ 2 := by
      rw [e0, Int.mul_ediv_cancel_left _ hp0]
    rw [e1, e2, ite_eq_left hd, ediv, Int.cast_zero, zero_mul, zero_mul, add_zero] at h
    simp only [hx]
    linear_combination h
  -- compare the two recursions
  have key : ∀ j, x j = x 0 * coeff j F ∧ x (j + 1) = x 0 * coeff (j + 1) F := by
    intro j
    induction j with
    | zero => exact ⟨by rw [hF0, mul_one], by rw [hx1, hF1, mul_comm]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [hx2 j, hF2 j, ih.1, ih.2]
      ring
  rw [← hx0]
  exact (key j).1

/-! ## The global ray identity and the lift -/

theorem bell_rayMult (k t : ℤ) (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    bell p (rayMult k t lam) = twistPoly k t p * invOfUnit (heckeLocal k lam p) 1 :=
  bell_eulerOf (constantCoeff_rayLocal k t lam) hp

theorem isMultiplicative_rayMult (k t : ℤ) (lam : ℕ → ℂ) : (rayMult k t lam).IsMultiplicative :=
  isMultiplicative_eulerOf (constantCoeff_rayLocal k t lam)

theorem isMultiplicative_twistAF (k t : ℤ) : (twistAF k t).IsMultiplicative :=
  isMultiplicative_eulerOf fun _ ↦ constantCoeff_invOfUnit_one _

theorem isMultiplicative_heckeAF (k : ℤ) (lam : ℕ → ℂ) : (heckeAF k lam).IsMultiplicative :=
  isMultiplicative_eulerOf fun _ ↦ constantCoeff_invOfUnit_one _

/-- **The ray identity**: if `c` is supported on `N ≡ 0, 3 (mod 4)` and Kohnen-eigen at every
prime, then `c(tn²) = c(t)·ρ(n)` for every `n ≥ 1` in a fundamental class `t·□`. -/
theorem ray_eq {k t : ℤ} (ht : PlusFundamental t) {c : ℤ → ℂ} (hc : DiscSupported c)
    {lam : ℕ → ℂ} (hK : ∀ p : ℕ, p.Prime → KohnenEigen p k c (lam p)) :
    ∀ n : ℕ, n ≠ 0 → c (t * (n : ℤ) ^ 2) = c t * rayMult k t lam n := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro hn
  rcases eq_or_ne n 1 with rfl | h1
  · rw [(isMultiplicative_rayMult k t lam).map_one]
    simp
  obtain ⟨p, hpdef⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
  have hp : p.Prime := hpdef ▸ Nat.minFac_prime h1
  have hpn : p ∣ n := hpdef ▸ Nat.minFac_dvd n
  obtain ⟨e, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hnm
    exact hpm (hnm ▸ hpn)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn (by rw [hnm, mul_zero])
  subst hnm
  have hlt : m < p ^ e * m := by
    have : 1 < p ^ e := Nat.one_lt_pow he hp.one_lt
    nlinarith [Nat.pos_of_ne_zero hm0]
  have hcop : Nat.Coprime (p ^ e) m :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  rw [(isMultiplicative_rayMult k t lam).map_mul_of_coprime hcop,
    show p ^ e * m = m * p ^ e by ring,
    ray_local ht hc hp (hK p hp) hpm e, ih m hlt hm0, ← coeff_bell, bell_rayMult k t lam hp]
  ring

/-- `c(t)` times an arithmetic function, pointwise. -/
def scaleAF (a : ℂ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ a * f n, by simp⟩

theorem scaleAF_apply (a : ℂ) (f : ArithmeticFunction ℂ) (n : ℕ) : scaleAF a f n = a * f n :=
  rfl

theorem mul_scaleAF (a : ℂ) (f g : ArithmeticFunction ℂ) :
    f * scaleAF a g = scaleAF a (f * g) := by
  ext n
  rw [scaleAF_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [scaleAF_apply]
  ring

theorem twistAF_mul_rayMult (k t : ℤ) (lam : ℕ → ℂ) :
    twistAF k t * rayMult k t lam = heckeAF k lam := by
  refine eq_of_bell_eq ((isMultiplicative_twistAF k t).mul (isMultiplicative_rayMult k t lam))
    (isMultiplicative_heckeAF k lam) fun p hp ↦ ?_
  rw [bell_mul hp, bell_rayMult k t lam hp, twistAF, heckeAF,
    bell_eulerOf (fun _ ↦ constantCoeff_invOfUnit_one _) hp,
    bell_eulerOf (fun _ ↦ constantCoeff_invOfUnit_one _) hp, ← mul_assoc,
    invOfUnit_mul _ _ (by rw [constantCoeff_twistPoly]; simp), one_mul]

/-- **The formal Shimura correspondence in the plus space**: for `c` Kohnen-eigen at every prime
with eigenvalues `λ_p` and a fundamental class `t·□`, `A_t(n) = c(t)·λ(n)` with
`Σ λ(n)n^{−s} = Π_p (1 − λ_pp^{−s} + p^{2k−3−2s})⁻¹`. -/
theorem shimuraLift_eq {k t : ℤ} (ht : PlusFundamental t) {c : ℤ → ℂ} (hc : DiscSupported c)
    {lam : ℕ → ℂ} (hK : ∀ p : ℕ, p.Prime → KohnenEigen p k c (lam p)) (n : ℕ) :
    shimuraLift k c t n = c t * heckeAF k lam n := by
  have hray : rayAF c t = scaleAF (c t) (rayMult k t lam) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [rayAF_apply hn, ray_eq ht hc hK n hn]
      rfl
  rw [shimuraLift, hray, mul_scaleAF, twistAF_mul_rayMult]
  rfl

/-- **Independence of the class**: `c(t′)·A_t = c(t)·A_{t′}`. -/
theorem shimuraLift_independent {k t t' : ℤ} (ht : PlusFundamental t) (ht' : PlusFundamental t')
    {c : ℤ → ℂ} (hc : DiscSupported c) {lam : ℕ → ℂ}
    (hK : ∀ p : ℕ, p.Prime → KohnenEigen p k c (lam p)) (n : ℕ) :
    c t' * shimuraLift k c t n = c t * shimuraLift k c t' n := by
  rw [shimuraLift_eq ht hc hK, shimuraLift_eq ht' hc hK]
  ring

/-! ## The Hecke series and the twist at prime powers -/

theorem bell_heckeAF (k : ℤ) (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    bell p (heckeAF k lam) * heckeLocal k lam p = 1 := by
  rw [heckeAF, bell_eulerOf (fun _ ↦ constantCoeff_invOfUnit_one _) hp,
    invOfUnit_mul _ _ (by rw [constantCoeff_heckeLocal]; simp)]

/-- `λ(p) = λ_p`. -/
theorem heckeAF_prime (k : ℤ) (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    heckeAF k lam p = lam p :=
  (bell_mul_heckePoly_eq_one_iff.mp (bell_heckeAF k lam hp)).2.1

/-- **The Hecke recursion of weight `2k − 2`**: `λ(p^{e+2}) = λ_pλ(p^{e+1}) − p^{2k−3}λ(p^e)`. -/
theorem heckeAF_rec (k : ℤ) (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    heckeAF k lam (p ^ (e + 2)) =
      lam p * heckeAF k lam (p ^ (e + 1)) - (p : ℂ) ^ (2 * k - 3) * heckeAF k lam (p ^ e) :=
  (bell_mul_heckePoly_eq_one_iff.mp (bell_heckeAF k lam hp)).2.2 e

/-- The twist at prime powers: `((−t/p)p^{k−2})^e`. -/
theorem twistAF_prime_pow (k t : ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    twistAF k t (p ^ e) = (rayChar t p * (p : ℂ) ^ (k - 2)) ^ e := by
  set a := rayChar t p * (p : ℂ) ^ (k - 2)
  have hb : bell p (twistAF k t) = invOfUnit (twistPoly k t p) 1 :=
    bell_eulerOf (fun _ ↦ constantCoeff_invOfUnit_one _) hp
  have hG : invOfUnit (twistPoly k t p) 1 = PowerSeries.mk fun n ↦ a ^ n := by
    have h1 : (PowerSeries.mk fun n ↦ a ^ n) * twistPoly k t p = 1 := by
      ext n
      rw [twistPoly, mul_sub, mul_one, map_sub, coeff_one, ← mul_assoc,
        mul_comm (PowerSeries.mk fun n ↦ a ^ n) (C a), mul_assoc]
      rcases n with _ | n
      · simp
      · rw [coeff_C_mul, coeff_succ_mul_X]
        simp [pow_succ]
        ring
    calc invOfUnit (twistPoly k t p) 1
        = (PowerSeries.mk fun n ↦ a ^ n) * twistPoly k t p * invOfUnit (twistPoly k t p) 1 := by
          rw [h1, one_mul]
      _ = PowerSeries.mk fun n ↦ a ^ n := by
          rw [mul_assoc, mul_invOfUnit _ _ (by rw [constantCoeff_twistPoly]; simp), mul_one]
  rw [← coeff_bell, hb, hG, coeff_mk]

/-- **The lift is the classical sum**: `A_t(n) = Σ_{d ∣ n} (−t/d)d^{k−2} c(t(n/d)²)`, with the
twist given at prime powers by `twistAF_prime_pow` and multiplicative
(`isMultiplicative_twistAF`). -/
theorem shimuraLift_apply (k : ℤ) (c : ℤ → ℂ) (t : ℤ) {n : ℕ} (hn : n ≠ 0) :
    shimuraLift k c t n = ∑ d ∈ n.divisors, twistAF k t d * c (t * ((n / d : ℕ) : ℤ) ^ 2) := by
  rw [shimuraLift, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b ↦ twistAF k t a * rayAF c t b)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [rayAF_apply]
  have hd' := Nat.mem_divisors.mp hd
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd'.1)
    (Nat.pos_of_dvd_of_pos hd'.1 (Nat.pos_of_ne_zero hn))).ne'

/-! ## Plus cusp forms -/

/-- **Shimura's correspondence on coefficients for `S⁺_{k−½}(Γ₀(4))`**: a plus cusp form with
`T(p²)h = λ_p h` for every prime `p` has, on every fundamental class `t·□`, the lift
`A_t = c(t)·λ` with `λ` multiplicative, `λ(p) = λ_p`, and the weight-`2k − 2` Hecke recursion. -/
theorem shimura_plusCuspForm {k t : ℤ} (ht : PlusFundamental t) (H : PlusCuspForm k)
    {lam : ℕ → ℂ} (hlam : ∀ p : ℕ, p.Prime → kohnenT k p H.coeff = lam p • H.coeff) (n : ℕ) :
    shimuraLift k H.coeff t n = H.coeff t * heckeAF k lam n := by
  have hc : DiscSupported H.coeff := fun N hN ↦ by
    by_contra h
    rcases H.coeff_plus N h with h' | h' <;> omega
  exact shimuraLift_eq ht hc (fun p hp ↦ (kohnenEigen_iff hc _).mpr (hlam p hp)) n

/-- The eigenvalues of the line generators: `λ_p = c(3p²) + (−3/p)p^{k−2}`. -/
noncomputable def lineEigen (k : ℤ) (d : ℤ → ℂ) (p : ℕ) : ℂ :=
  d ((p : ℤ) ^ 2 * 3) + (kronDisc (-3) p : ℂ) * (p : ℂ) ^ (k - 2)

/-- **Weight `19/2 ↔ 18`**: the lift of the class `3·□` of `φ_{10,1}`'s plus form is the
multiplicative function `λ` with `λ(p) = c(3p²) + (−3/p)p⁸` and the weight-18 Hecke recursion. -/
theorem shimura_phiTen (n : ℕ) :
    shimuraLift 10 phiTenCoeff 3 n = heckeAF 10 (lineEigen 10 phiTenCoeff) n := by
  have hc : DiscSupported phiTenCoeff := discSupported_discPart _
  have h3 : phiTenCoeff 3 = 1 := by simp [phiTenCoeff, discPart, phiC0_three]
  rw [shimuraLift_eq plusFundamental_three hc (fun p hp ↦ (kohnenEigen_iff hc _).mpr ?_) n, h3,
    one_mul]
  have := kohnenT_phiTen hp
  simpa [lineEigen] using this

/-- **Weight `23/2 ↔ 22`**, for `φ_{12,1}`. -/
theorem shimura_phiTwelve (n : ℕ) :
    shimuraLift 12 phiTwelveCoeff 3 n = heckeAF 12 (lineEigen 12 phiTwelveCoeff) n := by
  have hc : DiscSupported phiTwelveCoeff := discSupported_discPart _
  have h3 : phiTwelveCoeff 3 = 1 := by simp [phiTwelveCoeff, discPart, phiTwelveC0_three]
  rw [shimuraLift_eq plusFundamental_three hc (fun p hp ↦ (kohnenEigen_iff hc _).mpr ?_) n, h3,
    one_mul]
  have := kohnenT_phiTwelve hp
  simpa [lineEigen] using this

/-- **Weight `27/2 ↔ 26`**, for `φ_{14,1} = E₄φ_{10,1}`. -/
theorem shimura_phiFourteen (n : ℕ) :
    shimuraLift 14 (discPart phiC14) 3 n = heckeAF 14 (lineEigen 14 (discPart phiC14)) n := by
  have hc : DiscSupported (discPart phiC14) := discSupported_discPart _
  have h3 : discPart phiC14 3 = 1 := by simp [discPart, phiC14_three]
  rw [shimuraLift_eq plusFundamental_three hc (fun p hp ↦ (kohnenEigen_iff hc _).mpr ?_) n, h3,
    one_mul]
  have := kohnenT_phiFourteen hp
  simpa [lineEigen] using this

end TauTrack.ShimuraKohnen
