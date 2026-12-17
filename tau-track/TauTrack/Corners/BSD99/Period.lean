import TauTrack.Szpiro.FaltingsIsogeny11
import TauTrack.Szpiro.ManinLattice11
import TauTrack.Manin.Level11TwistThree
import TauTrack.Manin.Level11Integrality
import TauTrack.Manin.Level11Bilinear
import TauTrack.Corners.Twists.Twist99

/-!
# The real period of `E₉₉ = 11a3 ⊗ χ₋₃`

Let `f = η(z)²η(11z)²`, `I₀ = ∫₀^{i∞} f(z) dz = iκ` and `w = ∫_{−1/3}^0 f(z) dz`, `a = Re w > 0`.
The period lattice of 11a1 is `Λ₁ = 2πi·(ℤ·5I₀ + ℤ·w)` (Manin constant 1,
`Szpiro.modularParametrization11`). This file computes the real period of the twist `E₉₉` from it.

* **The imaginary points of `Λ₁`** are `ℤ·4πai` (`exists_eq_of_mem_E11C_of_re_eq_zero`), and
  `μ − μ̄ = 4πai` for `μ = 2πi·w ∈ Λ₁`.
* **`Λ₃ ⊂ Λ₁` and `μ − μ̄ ∈ Λ₃` for every `μ ∈ Λ₁`** (`periodLattice_E3C_le`,
  `sub_conj_mem_E3C`), for the lattice `Λ₃` of 11a3. Vélu's construction over `ℂ`
  (`Szpiro.FaltingsIsogeny`) gives `Λ₁ = Λ₃ + ℤz` with `(℘(z), ℘'(z)/2) = (−1/3, ±1/2)`, the image
  of the rational 5-torsion point `(0, 0)` of 11a3. Since `℘(z)` and `℘'(z)` are real, `z̄` has the
  same image, so `z − z̄ ∈ Λ₃` (`Szpiro.CurveLift.sub_mem_lattice_of_eq`); and `Λ₃ = Λ̄₃` because
  its invariants are real. So the imaginary points of `Λ₃` are those of `Λ₁`: `ℤ·4πai`.
* **`Λ₉₉ = u·Λ₃` with `u = i/√3`** (`periodLattice_E99C`): the change of variables
  `(u, r, s, t) = (i/√3, 0, 0, (u − 1)/2)` carries 11a3 to `E₉₉` over `ℂ` (`C99_smul`); TauCeti's
  `variableChange_periodLattice`.
* **`Ω(E₉₉) = 4πa/√3`** (`minimalRealPeriod_E99`): the real points of `u·Λ₃` are `u` times its
  imaginary points; `Δ(E₉₉) = −3⁶·11 < 0`, so the real period is the least positive real period
  (`Szpiro.RealPeriod.realPeriod_baseChange_eq`), and `y² − 3y = x³ + 3x² − 9` is globally minimal
  (`v₃(Δ) = 6 < 12`, `v₁₁(Δ) = 1`).

Classical source: the period lattice of a quadratic twist is `√d`-scaled (Silverman, *The
Arithmetic of Elliptic Curves*, X.2 and VI.3); here the scaling is made explicit through 11a3.
-/

open Complex PeriodPair WeierstrassCurve IsDedekindDomain
open scoped Real ComplexConjugate

namespace TauTrack.Corners.BSD99

open TauTrack.Manin TauTrack.Szpiro TauTrack.Szpiro.FaltingsIsogeny
open TauTrack.Corners.Twists.Twist99
open TauCeti.WorkedExamples (curve11a2 curve11a3 c₄_curve11a2)

/-! ### 1. The imaginary points of the lattice of 11a1 -/

theorem mem_periodLattice_E11C_iff' {z : ℂ} :
    z ∈ E11C.periodLattice ↔ ∃ l ∈ periodLattice11, 2 * π * I * l = z := by
  rw [mem_periodLattice_E11C_iff, TauTrack.S51.mem_omegaLattice11_iff]

/-- **The imaginary points of `Λ(11a1)` are `ℤ·4πai`**, `a = Re w`. -/
theorem exists_eq_of_mem_E11C_of_re_eq_zero {z : ℂ} (hz : z ∈ E11C.periodLattice)
    (hre : z.re = 0) : ∃ n : ℤ, z = n * (4 * π * (x 3).re * I) := by
  obtain ⟨l, hl, rfl⟩ := mem_periodLattice_E11C_iff'.mp hz
  have him : l.im = 0 := by
    have h : (2 * π * I * l).re = -(2 * π * l.im) := by
      simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
      ring
    rw [h] at hre
    have h2 : 2 * π * l.im = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)
  obtain ⟨n, rfl⟩ := exists_eq_of_mem_of_im_eq_zero hl him
  refine ⟨n, ?_⟩
  rw [five_mul_add_two_mul_x_three]
  ring

theorem x_three_mem_periodLattice11 : x 3 ∈ periodLattice11 := by
  rw [periodLattice11_eq]
  exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)

theorem twoPiI_x_three_mem_E11C : 2 * π * I * x 3 ∈ E11C.periodLattice :=
  mem_periodLattice_E11C_iff'.mpr ⟨x 3, x_three_mem_periodLattice11, rfl⟩

/-- `μ − μ̄ = 4πai` for `μ = 2πi·w`. -/
theorem sub_conj_twoPiI_x_three :
    2 * π * I * x 3 - conj (2 * π * I * x 3) = 4 * π * (x 3).re * I := by
  apply Complex.ext <;>
    simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, I_re, I_im, ofReal_re, ofReal_im,
      re_ofNat, im_ofNat] <;> ring

/-! ### 2. The lattice of 11a3 inside the lattice of 11a1 -/

/-- **`Λ₃ ⊂ Λ₁`, and `μ − μ̄ ∈ Λ₃` for every `μ ∈ Λ₁`.** -/
theorem periodLattice_E3C_le_and_sub_conj_mem :
    (E3Q.baseChange ℂ).periodLattice ≤ E11C.periodLattice ∧
      ∀ μ ∈ E11C.periodLattice, μ - conj μ ∈ (E3Q.baseChange ℂ).periodLattice := by
  obtain ⟨L, hL⟩ := (E3Q.baseChange ℂ).exists_periodPair_lattice_eq_periodLattice
  obtain ⟨hg₂, hg₃⟩ := g₂_g₃_of_periodLattice_eq hL.symm
  rw [c₄_baseChange_ℂ, c₄_curve11a3] at hg₂
  rw [c₆_baseChange_ℂ, c₆_curve11a3] at hg₃
  have h₂ : L.g₂ = ((16 / 12 : ℝ) : ℂ) := by rw [hg₂]; push_cast; ring
  have h₃ : L.g₃ = ((-152 / 216 : ℝ) : ℂ) := by rw [hg₃]; push_cast; ring
  obtain ⟨z, hz, h℘⟩ := L.exists_weierstrassP_eq (-1 / 3)
  have hsq : ℘'[L] z ^ 2 = 1 := by
    rw [L.derivWeierstrassP_sq z hz, h℘, hg₂, hg₃]
    norm_num
  have hy : ℘'[L] z ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  obtain ⟨h5, -, h2⟩ := five_mul_mem_of_chords L hz hy (ℓ₁ := 0) (x₂ := 2 / 3)
    (y₂ := -(℘'[L] z / 2)) (ℓ₂ := -℘'[L] z) (by rw [h℘, hg₂]; norm_num) (by rw [h℘]; ring)
    (by ring) (by rw [h℘]; norm_num) (by rw [h℘]; ring) (by rw [h℘]; linear_combination hsq)
  obtain ⟨M, hM⟩ := exists_periodPair_addSpan h5
  have hE : E11C.periodLattice = M.lattice := by
    refine periodLattice_eq_of_g₂_g₃ ?_ ?_
    · rw [g₂_eq h5 hz hM, h℘, h2, hg₂, c₄_baseChange_ℂ, c₄_curve11a2]
      norm_num
    · rw [g₃_eq h5 hz hM, h℘, h2, hg₂, hg₃, c₆_baseChange_ℂ, c₆_curve11a2]
      norm_num
  -- `z − z̄ ∈ Λ₃`: `z` and `z̄` have the same image `(−1/3, ℘'(z)/2)`, with `℘'(z) = ±1`.
  have hzc : z - conj z ∈ L.lattice := by
    have hcz : conj z ∉ L.lattice := fun h ↦ hz (by
      simpa using RealPeriod.conj_mem_lattice L h₂ h₃ h)
    have hp : ℘[L] z = ℘[L] (conj z) := by
      rw [RealPeriod.weierstrassP_conj L h₂ h₃, h℘, map_div₀, map_neg, map_one, map_ofNat]
    have hd : ℘'[L] z = ℘'[L] (conj z) := by
      rw [RealPeriod.derivWeierstrassP_conj L h₂ h₃]
      have hpm : ℘'[L] z = 1 ∨ ℘'[L] z = -1 := by
        have hm : (℘'[L] z - 1) * (℘'[L] z + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hm with h | h
        · left; linear_combination h
        · right; linear_combination h
      rcases hpm with h | h <;> rw [h] <;> simp
    exact CurveLift.sub_mem_lattice_of_eq L hz hcz hp hd
  refine ⟨?_, fun μ hμ ↦ ?_⟩
  · rw [hE, ← hL]
    exact lattice_le hM
  · rw [hE, hM] at hμ
    obtain ⟨l, hl, j, rfl⟩ := mem_addSpan.mp hμ
    rw [← hL]
    have hlc : conj l ∈ L.lattice := RealPeriod.conj_mem_lattice L h₂ h₃ hl
    have hsplit : l + j * z - conj (l + j * z) = (l - conj l) + j • (z - conj z) := by
      rw [zsmul_eq_mul, map_add, map_mul, map_intCast]
      ring
    rw [hsplit]
    exact add_mem (sub_mem hl hlc) (Submodule.smul_mem _ j hzc)

theorem periodLattice_E3C_le : (E3Q.baseChange ℂ).periodLattice ≤ E11C.periodLattice :=
  periodLattice_E3C_le_and_sub_conj_mem.1

theorem sub_conj_mem_E3C {μ : ℂ} (hμ : μ ∈ E11C.periodLattice) :
    μ - conj μ ∈ (E3Q.baseChange ℂ).periodLattice :=
  periodLattice_E3C_le_and_sub_conj_mem.2 μ hμ

/-- **`4πai ∈ Λ₃`.** -/
theorem fourPiI_mem_E3C : (4 * π * (x 3).re * I : ℂ) ∈ (E3Q.baseChange ℂ).periodLattice := by
  have h := sub_conj_mem_E3C twoPiI_x_three_mem_E11C
  rwa [sub_conj_twoPiI_x_three] at h

/-- **The imaginary points of `Λ(11a3)` are `ℤ·4πai`.** -/
theorem exists_eq_of_mem_E3C_of_re_eq_zero {z : ℂ} (hz : z ∈ (E3Q.baseChange ℂ).periodLattice)
    (hre : z.re = 0) : ∃ n : ℤ, z = n * (4 * π * (x 3).re * I) :=
  exists_eq_of_mem_E11C_of_re_eq_zero (periodLattice_E3C_le hz) hre

/-! ### 3. The twist over `ℂ`: `Λ₉₉ = (i/√3)·Λ₃` -/

theorem E3C_eq : E3Q.baseChange ℂ = ⟨0, -1, 1, 0, 0⟩ := by
  ext <;> simp [E3Q, curve11a3, WeierstrassCurve.baseChange]

theorem E99C_eq : E99.baseChange ℂ = ⟨0, 3, -3, 0, -9⟩ := by
  ext <;> simp [E99, curve99, WeierstrassCurve.baseChange]

/-- `√3` in `ℂ`. -/
noncomputable abbrev sqrt3C : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

theorem sqrt3C_sq : sqrt3C ^ 2 = 3 := by
  rw [sqrt3C, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The scaling factor `u = i√3/3 = i/√3`, with `u² = −1/3`. -/
noncomputable def u99 : ℂˣ :=
  Units.mk0 (I * sqrt3C / 3) (div_ne_zero (mul_ne_zero I_ne_zero
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')) (by norm_num))

theorem val_u99 : (u99 : ℂ) = I * sqrt3C / 3 := rfl

theorem u99_sq : (u99 : ℂ) ^ 2 = -1 / 3 := by
  rw [val_u99]
  linear_combination (sqrt3C ^ 2 / 9) * I_sq + (-1 / 9) * sqrt3C_sq

theorem u99_inv : ((u99⁻¹ : ℂˣ) : ℂ) = -3 * u99 := by
  rw [Units.val_inv_eq_inv_val]
  have h : (-3 * (u99 : ℂ)) * u99 = 1 := by linear_combination (-3) * u99_sq
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- The change of variables `(u, r, s, t) = (i/√3, 0, 0, (u − 1)/2)`. -/
noncomputable def C99 : VariableChange ℂ := ⟨u99, 0, 0, ((u99 : ℂ) - 1) / 2⟩

/-- **11a3 becomes `E₉₉` over `ℂ`** under `(u, r, s, t) = (i/√3, 0, 0, (u − 1)/2)`. -/
theorem C99_smul : C99 • (E3Q.baseChange ℂ) = E99.baseChange ℂ := by
  rw [E3C_eq, E99C_eq]
  have hi := u99_inv
  have h2 := u99_sq
  ext
  · simp only [variableChange_a₁, C99, hi]
    ring
  · simp only [variableChange_a₂, C99, hi]
    linear_combination (-9) * h2
  · simp only [variableChange_a₃, C99, hi]
    linear_combination (-27 * ((u99 : ℂ) ^ 2 - 1 / 3)) * h2
  · simp only [variableChange_a₄, C99, hi]
    ring
  · simp only [variableChange_a₆, C99, hi]
    linear_combination (-729 / 4 * ((u99 : ℂ) ^ 6 - 4 / 3 * (u99 : ℂ) ^ 4 +
      4 / 9 * (u99 : ℂ) ^ 2 - 4 / 27)) * h2

/-- **`Λ₉₉ = u·Λ₃`.** -/
theorem periodLattice_E99C : (E99.baseChange ℂ).periodLattice =
    (E3Q.baseChange ℂ).periodLattice.map (LinearMap.mulLeft ℤ (u99 : ℂ)) := by
  have h := variableChange_periodLattice (E := E3Q.baseChange ℂ) C99
  have e : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic], W = E99.baseChange ℂ →
      W.periodLattice = (E99.baseChange ℂ).periodLattice := by
    intro W _ hW
    subst hW
    rfl
  rw [← e _ C99_smul, h]
  rfl

/-! ### 4. The real period -/

/-- `Ω₉₉ = 4πa·√3/3 = 4πa/√3`, `a = Re w`. -/
noncomputable def omega99 : ℝ := 4 * π * (x 3).re * (Real.sqrt 3 / 3)

theorem omega99_pos : 0 < omega99 := by
  have ha := re_x_three_pos
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold omega99
  positivity

theorem u99_mul_fourPiI : (u99 : ℂ) * (-(4 * π * (x 3).re * I)) = (omega99 : ℂ) := by
  rw [val_u99, omega99]
  push_cast
  linear_combination (-(4 * π * (x 3).re * sqrt3C / 3)) * I_sq

theorem omega99_mem : (omega99 : ℂ) ∈ (E99.baseChange ℂ).periodLattice := by
  rw [periodLattice_E99C, Submodule.mem_map]
  exact ⟨_, neg_mem fourPiI_mem_E3C, u99_mul_fourPiI⟩

/-- **The real points of `Λ₉₉` are `ℤ·Ω₉₉`.** -/
theorem exists_eq_of_mem_E99C_of_im_eq_zero {z : ℂ} (hz : z ∈ (E99.baseChange ℂ).periodLattice)
    (him : z.im = 0) : ∃ n : ℤ, z = n * omega99 := by
  rw [periodLattice_E99C, Submodule.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hre : y.re = 0 := by
    have h : ((LinearMap.mulLeft ℤ (u99 : ℂ)) y).im = Real.sqrt 3 / 3 * y.re := by
      have e : I * sqrt3C / 3 * y = ((Real.sqrt 3 / 3 : ℝ) : ℂ) * (I * y) := by
        push_cast
        ring
      rw [LinearMap.mulLeft_apply, val_u99, e, im_ofReal_mul, I_mul_im]
    rw [h] at him
    exact (mul_eq_zero.mp him).resolve_left (by positivity)
  obtain ⟨n, rfl⟩ := exists_eq_of_mem_E3C_of_re_eq_zero hy hre
  refine ⟨-n, ?_⟩
  rw [LinearMap.mulLeft_apply, ← u99_mul_fourPiI]
  push_cast
  ring

theorem Δ_E99 : E99.Δ = -8019 := by
  simp [E99, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_curve99]

/-- **The real period of `E₉₉` is `4πa/√3`**, `a = Re ∫_{−1/3}^0 f(z) dz`. -/
theorem realPeriod_E99 : (E99.baseChange ℝ).realPeriod = omega99 :=
  RealPeriod.realPeriod_baseChange_eq E99 (by rw [Δ_E99]; norm_num) omega99_pos omega99_mem
    fun _ hz him ↦ exists_eq_of_mem_E99C_of_im_eq_zero hz him

/-! ### 5. Global minimality -/

theorem asIdeal_eq_span_of_mem {v : HeightOneSpectrum ℤ} {p : ℤ} (hp : Prime p)
    (h : p ∈ v.asIdeal) : v.asIdeal = Ideal.span {p} :=
  (((Ideal.span_singleton_prime hp.ne_zero).2 hp).isMaximal (by simpa using hp.ne_zero)).eq_of_le
    v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h) |>.symm

/-- **`y² − 3y = x³ + 3x² − 9` is a global minimal equation**: `Δ = −3⁶·11`, and `v_p(Δ) < 12`
at both primes of bad reduction. -/
theorem isGlobalMinimal_E99 : IsGlobalMinimal ℤ E99 := by
  refine IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  by_cases h3 : (3 : ℤ) ∈ v.asIdeal
  · refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
    rw [asIdeal_eq_span_of_mem Int.prime_three h3, Ideal.span_singleton_pow,
      Ideal.span_singleton_dvd_span_singleton_iff_dvd, Δ_curve99]
    norm_num
  by_cases h11 : (11 : ℤ) ∈ v.asIdeal
  · refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
    rw [asIdeal_eq_span_of_mem (Int.prime_iff_natAbs_prime.mpr (by norm_num)) h11,
      Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd, Δ_curve99]
    norm_num
  refine isMinimal_baseChange_of_Δ_notMem_or_c₄_notMem _ (Or.inl ?_)
  rw [Δ_curve99]
  intro h
  have h' : (3 : ℤ) ^ 6 * 11 ∈ v.asIdeal := by
    have := neg_mem h
    norm_num at this ⊢
    exact this
  rcases v.isPrime.mem_or_mem h' with h | h
  · exact h3 (v.isPrime.mem_of_pow_mem 6 h)
  · exact h11 h

/-- **`Ω(E₉₉) = 4πa/√3`** for the minimal model, `a = Re ∫_{−1/3}^0 f(z) dz`. -/
theorem minimalRealPeriod_E99 : E99.minimalRealPeriod = omega99 := by
  rw [isGlobalMinimal_E99.minimalRealPeriod_eq, realPeriod_E99]

end TauTrack.Corners.BSD99
