module

public import TauTrack.ShimuraKohnen.PosPlusSpace
public import TauTrack.S62.StripParseval
public import TauTrack.RankinSelberg.StripLIntegral

/-!
# Positive-discriminant components `hMuOfDPos` and their `u`-integrals

Analogues for `PosPlusCuspForm lam` of `hMuOfD` (`LiftZeroAllD`), `exists_norm_hMu_sum_le`
(`LiftFourierM3`) and `integral_Ico_hMuOfD_mul` (`LiftFourierAllD`).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.RankinSelberg

/-- The component `h_{(t·J) mod 2}` of a positive plus-space form. -/
noncomputable def hMuOfDPos (t : ℕ) {lam : ℕ} (H : PosPlusCuspForm lam) (J : ℤ) (τ : ℍ) : ℂ :=
  if Even ((t : ℤ) * J) then H.hMu0 τ else H.hMu1 τ

@[simp] theorem hMuOfDPos_two_mul (t : ℕ) {lam : ℕ} (H : PosPlusCuspForm lam) (k : ℤ) (τ : ℍ) :
    hMuOfDPos t H (2 * k) τ = H.hMu0 τ := by
  unfold hMuOfDPos
  exact ite_eq_left ⟨(t : ℤ) * k, by ring⟩

theorem hMuOfDPos_odd_two_mul_add_one {t : ℕ} (ht : Odd t) {lam : ℕ} (H : PosPlusCuspForm lam)
    (k : ℤ) (τ : ℍ) : hMuOfDPos t H (2 * k + 1) τ = H.hMu1 τ := by
  unfold hMuOfDPos
  have h1 : Odd (t : ℤ) := by exact_mod_cast ht
  have h2 : Odd (2 * k + 1) := ⟨k, rfl⟩
  exact ite_eq_right (Int.not_even_iff_odd.mpr (h1.mul h2))

theorem hMuOfDPos_of_even {t : ℕ} (ht : Even t) {lam : ℕ} (H : PosPlusCuspForm lam) (J : ℤ)
    (τ : ℍ) : hMuOfDPos t H J τ = H.hMu0 τ := by
  unfold hMuOfDPos
  have h1 : Even (t : ℤ) := by exact_mod_cast ht
  exact ite_eq_left (h1.mul_right J)

theorem norm_hMuOfDPos_le (t : ℕ) {lam : ℕ} (H : PosPlusCuspForm lam) (J : ℤ) (τ : ℍ) :
    ‖hMuOfDPos t H J τ‖ ≤ ‖H.hMu0 τ‖ + ‖H.hMu1 τ‖ := by
  unfold hMuOfDPos
  split_ifs
  · linarith [norm_nonneg (H.hMu1 τ)]
  · linarith [norm_nonneg (H.hMu0 τ)]

theorem measurable_hMuOfDPos (t : ℕ) {lam : ℕ} (H : PosPlusCuspForm lam) (J : ℤ) :
    Measurable (hMuOfDPos t H J) := by
  unfold hMuOfDPos
  split_ifs
  · exact (H.continuous_comp 0).measurable
  · exact (H.continuous_comp 1).measurable

/-! ## The bound on `|h₀| + |h₁|` -/

theorem exists_norm_hMuPos_sum_le {lam : ℕ} (H : PosPlusCuspForm lam) :
    ∃ A, 0 ≤ A ∧ ∀ τ : ℍ,
      ‖H.hMu0 τ‖ + ‖H.hMu1 τ‖ ≤ A * (τ.im + τ.im⁻¹) ^ (lam + 1) * Real.exp (-(π * τ.im / 2)) := by
  obtain ⟨C, hC0, hC⟩ := H.exists_norm_comp_le_exp one_pos
  obtain ⟨P, hP⟩ := exists_bound_petNormPos H
  have hP0 : 0 ≤ P := (petNormPos_nonneg H UpperHalfPlane.I).trans (hP _)
  refine ⟨2 * C + (1 + 2 * P) * Real.exp (π / 2), by positivity, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set w := v + v⁻¹ with hw
  have hvi : 0 < v⁻¹ := inv_pos.mpr hv
  have hw1 : 1 ≤ w := one_le_add_inv hv
  have hW : 1 ≤ w ^ (lam + 1) := one_le_pow₀ hw1
  have hE : 0 < Real.exp (-(π * v / 2)) := Real.exp_pos _
  rcases le_or_gt 1 v with h1 | h1
  · have ha := hC τ (by simpa using h1) 0
    have hb := hC τ (by simpa using h1) 1
    have e : π / 2 * (τ : ℂ).im = π * v / 2 := by rw [UpperHalfPlane.coe_im, hvdef]; ring
    rw [e] at ha hb
    have ha' : ‖H.hMu0 τ‖ ≤ C * Real.exp (-(π * v / 2)) := ha
    have hb' : ‖H.hMu1 τ‖ ≤ C * Real.exp (-(π * v / 2)) := hb
    have h0 : 0 ≤ (2 * C + (1 + 2 * P) * Real.exp (π / 2)) * Real.exp (-(π * v / 2)) := by
      positivity
    have hC' : 0 ≤ (1 + 2 * P) * Real.exp (π / 2) * Real.exp (-(π * v / 2)) := by positivity
    nlinarith
  · have hp := hP τ
    unfold petNormPos at hp
    have hV : 0 < v ^ ((lam : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hv _
    have hinv1 : 1 ≤ v⁻¹ := ((one_lt_inv₀ hv).mpr h1).le
    have h3 : (v ^ ((lam : ℝ) + 1 / 2))⁻¹ ≤ w ^ (lam + 1) := by
      rw [← Real.inv_rpow hv.le]
      calc v⁻¹ ^ ((lam : ℝ) + 1 / 2) ≤ v⁻¹ ^ (((lam + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hinv1 (by push_cast; linarith)
        _ = v⁻¹ ^ (lam + 1) := Real.rpow_natCast _ _
        _ ≤ w ^ (lam + 1) := pow_le_pow_left₀ hvi.le (by linarith) _
    have hp' : (‖H.hMu0 τ‖ ^ 2 + ‖H.hMu1 τ‖ ^ 2) * v ^ ((lam : ℝ) + 1 / 2) ≤ P := hp
    have h4 : ‖H.hMu0 τ‖ ^ 2 + ‖H.hMu1 τ‖ ^ 2 ≤ P * w ^ (lam + 1) := by
      have : ‖H.hMu0 τ‖ ^ 2 + ‖H.hMu1 τ‖ ^ 2 ≤ P * (v ^ ((lam : ℝ) + 1 / 2))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hV]; exact hp'
      exact this.trans (mul_le_mul_of_nonneg_left h3 hP0)
    have h5 : ‖H.hMu0 τ‖ + ‖H.hMu1 τ‖ ≤ 1 + 2 * (‖H.hMu0 τ‖ ^ 2 + ‖H.hMu1 τ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖H.hMu0 τ‖ - ‖H.hMu1 τ‖), sq_nonneg (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖ - 1),
        norm_nonneg (H.hMu0 τ), norm_nonneg (H.hMu1 τ)]
    have h6 : 1 ≤ Real.exp (π / 2) * Real.exp (-(π * v / 2)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    calc ‖H.hMu0 τ‖ + ‖H.hMu1 τ‖ ≤ (1 + 2 * P) * w ^ (lam + 1) := by nlinarith
      _ ≤ (1 + 2 * P) * w ^ (lam + 1) * (Real.exp (π / 2) * Real.exp (-(π * v / 2))) :=
          le_mul_of_one_le_right (by positivity) h6
      _ ≤ (2 * C + (1 + 2 * P) * Real.exp (π / 2)) * w ^ (lam + 1) *
            Real.exp (-(π * v / 2)) := by
          have : 0 ≤ 2 * C * w ^ (lam + 1) * Real.exp (-(π * v / 2)) := by positivity
          nlinarith

/-! ## The `u`-integral -/

/-- Orthogonality for a series `Σ a(n) e((n + δ) τ)` (`n : ℕ`). -/
theorem integral_Ico_natSeries_mul (a : ℕ → ℂ) (δ : ℝ) (f : ℂ → ℂ)
    (hf : ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * ((n : ℂ) + (δ : ℂ)) * τ)) (f τ))
    {v : ℝ} (hv : 0 < v)
    (hs : Summable fun n : ℕ ↦ ‖a n‖ * Real.exp (-(2 * π * ((n : ℝ) + δ) * v))) (m : ℕ) :
    ∫ x in Set.Ico (0 : ℝ) 1, f ((x : ℂ) + v * I) *
        cexp (-(2 * π * I * ((m : ℂ) + (δ : ℂ)) * x)) =
      a m * Real.exp (-(2 * π * ((m : ℝ) + δ) * v)) := by
  set g : ℕ → ℝ → ℂ := fun n x ↦ (a n * Real.exp (-(2 * π * ((n : ℝ) + δ) * v))) *
    cexp (2 * π * I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * x) with hg
  have hpt : ∀ x : ℝ, f ((x : ℂ) + v * I) * cexp (-(2 * π * I * ((m : ℂ) + (δ : ℂ)) * x)) =
      ∑' n, g n x := by
    intro x
    have him : 0 < ((x : ℂ) + v * I).im := by simpa using hv
    rw [← (hf _ him).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [hg]
    have e : cexp (2 * π * I * ((n : ℂ) + (δ : ℂ)) * ((x : ℂ) + v * I)) *
        cexp (-(2 * π * I * ((m : ℂ) + (δ : ℂ)) * x)) =
        ((Real.exp (-(2 * π * ((n : ℝ) + δ) * v)) : ℝ) : ℂ) *
          cexp (2 * π * I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * x) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination (2 * π * ((n : ℂ) + (δ : ℂ)) * v) * I_sq
    rw [mul_assoc, e]
    ring
  have hnorm : ∀ n x, ‖g n x‖ = ‖a n‖ * Real.exp (-(2 * π * ((n : ℝ) + δ) * v)) := by
    intro n x
    simp only [hg]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp]
    simp
  have hmeas : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    fun n ↦ (by simp only [hg]; fun_prop : Continuous (g n)).aestronglyMeasurable
  have hfin : ∑' n, ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖g n x‖ₑ ≠ ⊤ := by
    have e : ∀ n, ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖g n x‖ₑ =
        ENNReal.ofReal (‖a n‖ * Real.exp (-(2 * π * ((n : ℝ) + δ) * v))) := by
      intro n
      simp_rw [← ofReal_norm, hnorm]
      simp [Real.volume_Ico]
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
    exact ENNReal.ofReal_ne_top
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ hpt x), integral_tsum hmeas hfin]
  have hval : ∀ n : ℕ, ∫ x in Set.Ico (0 : ℝ) 1, g n x =
      if n = m then a m * Real.exp (-(2 * π * ((m : ℝ) + δ) * v)) else 0 := by
    intro n
    simp only [hg]
    rw [integral_const_mul, TauTrack.Siegel.integral_Ico_exp_int]
    by_cases h : n = m
    · subst h; simp
    · have : ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
      simp [h, this]
  simp_rw [hval]
  exact tsum_ite_eq m _

theorem integral_Ico_hMu0_mul_pos {lam : ℕ} (H : PosPlusCuspForm lam) {v : ℝ} (hv : 0 < v)
    (m : ℕ) :
    ∫ x in Set.Ico (0 : ℝ) 1, H.hMu0 ((x : ℂ) + v * I) * cexp (-(2 * π * I * m * x)) =
      H.coeff (4 * m) * Real.exp (-(2 * π * m * v)) := by
  have hs : Summable fun n : ℕ ↦ ‖H.coeff (4 * n)‖ *
      Real.exp (-(2 * π * ((n : ℝ) + (0 : ℝ)) * v)) := by
    have hinj : Function.Injective (fun n : ℕ ↦ 4 * n) := fun a b h ↦ by
      simp only at h; omega
    refine ((H.qsummable (v / 4) (by positivity)).comp_injective hinj).congr fun n ↦ ?_
    simp only [Function.comp]
    congr 2
    push_cast
    ring
  have := integral_Ico_natSeries_mul (fun n ↦ H.coeff (4 * n)) 0 H.hMu0 (fun τ hτ ↦ by
    simpa using H.hasSum_hMu0_complex hτ) hv hs m
  simpa using this

theorem integral_Ico_hMu1_mul_pos {lam : ℕ} (H : PosPlusCuspForm lam) {v : ℝ} (hv : 0 < v)
    (m : ℕ) :
    ∫ x in Set.Ico (0 : ℝ) 1, H.hMu1 ((x : ℂ) + v * I) *
        cexp (-(2 * π * I * ((m : ℂ) + 1 / 4) * x)) =
      H.coeff (4 * m + 1) * Real.exp (-(2 * π * ((m : ℝ) + 1 / 4) * v)) := by
  have hs : Summable fun n : ℕ ↦ ‖H.coeff (4 * n + 1)‖ *
      Real.exp (-(2 * π * ((n : ℝ) + (1 / 4 : ℝ)) * v)) := by
    have hinj : Function.Injective (fun n : ℕ ↦ 4 * n + 1) := fun a b h ↦ by
      simp only at h; omega
    refine ((H.qsummable (v / 4) (by positivity)).comp_injective hinj).congr fun n ↦ ?_
    simp only [Function.comp]
    congr 2
    push_cast
    ring
  have := integral_Ico_natSeries_mul (fun n ↦ H.coeff (4 * n + 1)) (1 / 4) H.hMu1
    (fun τ hτ ↦ by
      have h := H.hasSum_hMu1_complex hτ
      push_cast
      exact h) hv hs m
  rw [Complex.ofReal_exp]
  push_cast at this ⊢
  exact this

/-- Parity/index bookkeeping. -/
theorem idx_aux (t n : ℕ) (ht : t % 4 = 0 ∨ t % 4 = 1) :
    (Even (t * n) ∧ ∃ m : ℕ, t * n ^ 2 = 4 * m) ∨
      (¬ Even (t * n) ∧ ∃ m : ℕ, t * n ^ 2 = 4 * m + 1) := by
  obtain ⟨s, hs⟩ : ∃ s, t = 4 * s ∨ t = 4 * s + 1 := ⟨t / 4, by omega⟩
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · left
    rcases hs with rfl | rfl
    · exact ⟨⟨2 * s * (2 * j), by ring⟩, s * (2 * j) ^ 2, by ring⟩
    · exact ⟨⟨(4 * s + 1) * j, by ring⟩, (4 * s + 1) * j ^ 2, by ring⟩
  · rcases hs with rfl | rfl
    · left
      exact ⟨⟨2 * s * (2 * j + 1), by ring⟩, s * (2 * j + 1) ^ 2, by ring⟩
    · right
      refine ⟨?_, (4 * s + 1) * (j ^ 2 + j) + s, by ring⟩
      have h1 : Odd (4 * s + 1) := ⟨2 * s, by ring⟩
      have h2 : Odd (2 * j + 1) := ⟨j, rfl⟩
      exact Nat.not_even_iff_odd.mpr (h1.mul h2)

theorem even_int_iff_natAbs (t : ℕ) (J : ℤ) : Even ((t : ℤ) * J) ↔ Even (t * J.natAbs) := by
  rw [Int.even_mul, Nat.even_mul, Int.even_natCast, ← Int.natAbs_even]

open TauTrack.RankinSelberg in
/-- **Unified `u`-integral for every `t` with `t ≡ 0, 1 (mod 4)` and every `J : ℤ`**. -/
theorem integral_Ico_hMuOfDPos_mul {t : ℕ} (ht : t % 4 = 0 ∨ t % 4 = 1)
    {lam : ℕ} (H : PosPlusCuspForm lam) {v : ℝ} (hv : 0 < v) (J : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, hMuOfDPos t H J (pt x hv) *
        cexp (-(2 * π * I * ((t : ℂ) * (J : ℂ) ^ 2 / 4) * x)) =
      H.coeff (t * J.natAbs ^ 2) * Real.exp (-(2 * π * ((t : ℝ) * (J : ℝ) ^ 2 / 4) * v)) := by
  have hJ2 : ((J.natAbs : ℕ) : ℤ) ^ 2 = J ^ 2 := Int.natAbs_sq J
  rcases idx_aux t J.natAbs ht with ⟨he, m, hm⟩ | ⟨ho, m, hm⟩
  · have hev : Even ((t : ℤ) * J) := (even_int_iff_natAbs t J).mpr he
    have hZ : (t : ℤ) * J ^ 2 = 4 * m := by rw [← hJ2]; exact_mod_cast hm
    have hexpC : ((t : ℂ) * (J : ℂ) ^ 2 / 4 : ℂ) = (m : ℂ) := by
      have hmC : (t : ℂ) * (J : ℂ) ^ 2 = 4 * (m : ℂ) := by exact_mod_cast hZ
      rw [hmC]; ring
    have hexpR : ((t : ℝ) * (J : ℝ) ^ 2 / 4 : ℝ) = (m : ℝ) := by
      have hmR : (t : ℝ) * (J : ℝ) ^ 2 = 4 * (m : ℝ) := by exact_mod_cast hZ
      rw [hmR]; ring
    have hh : ∀ x : ℝ, hMuOfDPos t H J (pt x hv) = H.hMu0 (pt x hv) := fun x ↦ by
      unfold hMuOfDPos; exact ite_eq_left hev
    simp only [hh, coe_pt, hexpC, hexpR, hm]
    exact integral_Ico_hMu0_mul_pos H hv m
  · have hev : ¬ Even ((t : ℤ) * J) := fun h ↦ ho ((even_int_iff_natAbs t J).mp h)
    have hZ : (t : ℤ) * J ^ 2 = 4 * m + 1 := by rw [← hJ2]; exact_mod_cast hm
    have hexpC : ((t : ℂ) * (J : ℂ) ^ 2 / 4 : ℂ) = (m : ℂ) + 1 / 4 := by
      have hmC : (t : ℂ) * (J : ℂ) ^ 2 = 4 * (m : ℂ) + 1 := by exact_mod_cast hZ
      rw [hmC]; ring
    have hexpR : ((t : ℝ) * (J : ℝ) ^ 2 / 4 : ℝ) = (m : ℝ) + 1 / 4 := by
      have hmR : (t : ℝ) * (J : ℝ) ^ 2 = 4 * (m : ℝ) + 1 := by exact_mod_cast hZ
      rw [hmR]; ring
    have hh : ∀ x : ℝ, hMuOfDPos t H J (pt x hv) = H.hMu1 (pt x hv) := fun x ↦ by
      unfold hMuOfDPos; exact ite_eq_right hev
    simp only [hh, coe_pt, hexpC, hexpR, hm]
    exact integral_Ico_hMu1_mul_pos H hv m

end TauTrack.ShimuraKohnen
