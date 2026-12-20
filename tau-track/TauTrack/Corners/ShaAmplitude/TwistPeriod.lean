module

public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
public import TauTrack.Szpiro.RealPeriodLattice

/-!
# The real period of a quadratic twist

For a Weierstrass curve `E` over `ℝ` and a twist `E^D = E.quadraticTwistOf t n` of discriminant
`D = t² − 4n < 0`, the invariants are `b₂ ↦ D b₂`, `b₄ ↦ D² b₄`, `b₆ ↦ D³ b₆`; the change of
variables of scaling factor `u = 1/√|D|` carries the twist by `−1` to a model with the same
`b`-invariants as `E^D`. Since the real period depends only on `Ψ₂Sq = 4X³ + b₂X² + 2b₄X + b₆`,

  `√|D| · Ω(E^D) = Ω⁻(E)`,  `Ω⁻(E) := Ω(E^{(−1)})`

(`sqrt_mul_realPeriod_quadraticTwistOf`). Over `ℚ`, with any change of variables `C` carrying
`E^D` to a global minimal equation,

  `√|D| · Ω_min(E^D) = |u_C| · Ω⁻(E)`

(`sqrt_mul_minimalRealPeriod_quadraticTwistOf`). This is the period relation used with Gross's
formula: `Ω⁻(E)` is the real period of the twist by `−1`, which for `Δ(E) < 0` is the least
positive imaginary period of the lattice of `E` divided by `i`
(`negOnePeriod_baseChange_eq`), and `u_C` is the `u_D` of `sha_amplitude.py`.

* `realPeriod_eq_of_b`: the real period depends only on `b₂, b₄, b₆`.
* `negOnePeriod`: `Ω⁻(E) = Ω(E^{(−1)})`, the real period of `E.quadraticTwistOf 0 (1/4)`.
* `negOnePeriod_baseChange_eq`: for `E/ℚ` with `Δ < 0`, `Ω⁻` is read off the period lattice: the
  positive `ω` with `ωi` generating the purely imaginary points.

Classical links (recalled): the twist `E^D` has period lattice `D^{−1/2} Λ_E`
(J. Silverman, *The Arithmetic of Elliptic Curves*, X.2); the relation `√|D|·Ω(E^D) = u_D·Ω⁻(E)`
for `D < 0` is the one used by B. Gross (1987, §11) and by Birch's twisted modular symbols
(B. Birch, *Elliptic curves over ℚ: a progress report*, 1971).
-/

@[expose] public section

open Complex WeierstrassCurve

namespace TauTrack.Corners.ShaAmplitude

/-- **The real period depends only on `b₂, b₄, b₆`**, through `Ψ₂Sq = 4X³ + b₂X² + 2b₄X + b₆`. -/
theorem realPeriod_eq_of_b {W W' : WeierstrassCurve ℝ} (h₂ : W.b₂ = W'.b₂) (h₄ : W.b₄ = W'.b₄)
    (h₆ : W.b₆ = W'.b₆) : W.realPeriod = W'.realPeriod := by
  have h : W.Ψ₂Sq = W'.Ψ₂Sq := by
    simp only [WeierstrassCurve.Ψ₂Sq, h₂, h₄, h₆]
  rw [realPeriod_def, realPeriod_def, realPeriodLIntegral_eq_lintegral,
    realPeriodLIntegral_eq_lintegral, h]

/-- **`Ω⁻(E)`**: the real period of the twist of `E` by `−1`, the model
`E.quadraticTwistOf 0 (1/4)` with `b₂ ↦ −b₂`, `b₄ ↦ b₄`, `b₆ ↦ −b₆`. -/
noncomputable def negOnePeriod (W : WeierstrassCurve ℝ) : ℝ :=
  (W.quadraticTwistOf 0 (1 / 4)).realPeriod

/-- **The period relation over `ℝ`**: for `D = t² − 4n < 0`,
`√|D| · Ω(E.quadraticTwistOf t n) = Ω⁻(E)`. -/
theorem sqrt_mul_realPeriod_quadraticTwistOf (W : WeierstrassCurve ℝ) {t n : ℝ}
    (hD : t ^ 2 - 4 * n < 0) :
    √(-(t ^ 2 - 4 * n)) * (W.quadraticTwistOf t n).realPeriod = negOnePeriod W := by
  have hpos : 0 < -(t ^ 2 - 4 * n) := by linarith
  set s := √(-(t ^ 2 - 4 * n)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
  have hss : s ^ 2 = -(t ^ 2 - 4 * n) := Real.sq_sqrt hpos.le
  let C : VariableChange ℝ := ⟨Units.mk0 s⁻¹ (inv_ne_zero hs0.ne'), 0, 0, 0⟩
  have hCu : ((C.u⁻¹ : ℝˣ) : ℝ) = s := by simp [C]
  have key : (W.quadraticTwistOf t n).realPeriod =
      (C • W.quadraticTwistOf 0 (1 / 4)).realPeriod := by
    apply realPeriod_eq_of_b
    · rw [variableChange_b₂, hCu, b₂_quadraticTwistOf, b₂_quadraticTwistOf]
      simp only [C]
      linear_combination W.b₂ * hss
    · rw [variableChange_b₄, hCu, b₄_quadraticTwistOf, b₄_quadraticTwistOf, b₂_quadraticTwistOf]
      simp only [C]
      linear_combination (-(W.b₄ * (s ^ 2 - (t ^ 2 - 4 * n)))) * hss
    · rw [variableChange_b₆, hCu, b₆_quadraticTwistOf, b₆_quadraticTwistOf, b₄_quadraticTwistOf,
        b₂_quadraticTwistOf]
      simp only [C]
      linear_combination
        (W.b₆ * (s ^ 4 - s ^ 2 * (t ^ 2 - 4 * n) + (t ^ 2 - 4 * n) ^ 2)) * hss
  rw [key, realPeriod_variableChange, negOnePeriod]
  simp only [C, Units.val_mk0, abs_inv, abs_of_pos hs0]
  field_simp

/-- **The period relation over `ℚ`**: for `D = t² − 4n < 0` and a change of variables `C` carrying
`E^D = E.quadraticTwistOf t n` to a global minimal equation,
`√|D| · Ω_min(E^D) = |u_C| · Ω⁻(E_ℝ)`. -/
theorem sqrt_mul_minimalRealPeriod_quadraticTwistOf (E : WeierstrassCurve ℚ) {t n : ℚ}
    (hD : t ^ 2 - 4 * n < 0) [(E.quadraticTwistOf t n).IsElliptic] {C : VariableChange ℚ}
    (hC : IsGlobalMinimal ℤ (C • E.quadraticTwistOf t n)) :
    √(-((t : ℝ) ^ 2 - 4 * n)) * (E.quadraticTwistOf t n).minimalRealPeriod =
      |((C.u : ℚ) : ℝ)| * negOnePeriod (E.baseChange ℝ) := by
  have hD' : (t : ℝ) ^ 2 - 4 * n < 0 := by exact_mod_cast hD
  rw [minimalRealPeriod_eq_abs_mul _ hC, baseChange_quadraticTwistOf, mul_left_comm,
    eq_ratCast, eq_ratCast, sqrt_mul_realPeriod_quadraticTwistOf _ hD']

/-- **`Ω⁻` from the period lattice.** For `E/ℚ` with `Δ < 0`, if `ω > 0`, `ωi` lies in the period
lattice of `E_ℂ`, and every purely imaginary period is an integer multiple of `ωi`, then
`Ω⁻(E_ℝ) = ω`. The lattice of the twist by `−1` is `i·Λ_E`. -/
theorem negOnePeriod_baseChange_eq (W : WeierstrassCurve ℚ) [W.IsElliptic] (hΔ : W.Δ < 0)
    {ω : ℝ} (hω : 0 < ω) (hωL : (ω * I : ℂ) ∈ (W.baseChange ℂ).periodLattice)
    (himag : ∀ z ∈ (W.baseChange ℂ).periodLattice, z.re = 0 → ∃ n : ℤ, z = n * (ω * I)) :
    negOnePeriod (W.baseChange ℝ) = ω := by
  obtain ⟨L₀, hL, h₂, h₃⟩ := Szpiro.RealPeriod.exists_periodPair_baseChange W
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  set c : ℂˣ := Units.mk0 I hI
  have hc : (c : ℂ) = I := rfl
  refine Szpiro.RealPeriod.realPeriod_eq_of_lattice _ ?_ (L := c • L₀) ?_ ?_ hω ?_ ?_
  · rw [Δ_quadraticTwistOf]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_ratCast]
    have : ((W.Δ : ℚ) : ℝ) < 0 := by exact_mod_cast hΔ
    nlinarith
  · rw [PeriodPair.g₂_smul, h₂, hc, c₄_quadraticTwistOf]
    push_cast
    simp
  · have h6 : I ^ 6 = -1 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
    rw [PeriodPair.g₃_smul, h₃, hc, h6, c₆_quadraticTwistOf]
    push_cast
    ring
  · have h := (PeriodPair.mul_mem_lattice_smul_iff (L := L₀) (c := c) (x := -(ω * I))).mpr
      (by rw [hL]; exact neg_mem hωL)
    convert h using 1
    rw [hc]
    linear_combination (ω : ℂ) * I_sq
  · intro z hz him
    have hz' : -(I * z) ∈ L₀.lattice := by
      have : (c : ℂ) * (-(I * z)) = z := by rw [hc]; linear_combination (-z) * I_sq
      rw [← PeriodPair.mul_mem_lattice_smul_iff (c := c), this]
      exact hz
    rw [hL] at hz'
    obtain ⟨m, hm⟩ := himag _ hz' (by simp [him])
    refine ⟨-m, ?_⟩
    have : z = I * (-(I * z)) := by linear_combination z * I_sq
    rw [this, hm]
    push_cast
    linear_combination ((m : ℂ) * ω) * I_sq

end TauTrack.Corners.ShaAmplitude
