module

public import TauTrack.ShimuraKohnen.LiftFourierAllD
public import TauTrack.ShimuraKohnen.HMuPosAllD
public import TauTrack.ShimuraKohnen.LiftZeroPosAllD
public import TauTrack.ShimuraKohnen.LiftUnfoldPosAllD

/-!
# Positive-discriminant lift: the `(n, J)`-family, strip domination, `u`- and strip integrals

Positive twin of `LiftFourierAllD.lean` for every fundamental `D > 0` (including `D = 1`), datum
`kdDPos D hD hDpos`, and `H : PosPlusCuspForm lam` (no parity hypothesis).

* `tTPos`, `hasSum_tTPos_J`, `majTPos`, `norm_tTPos_le`, `hasSum_majTPos`, `hasSum_tTPos`,
  `exists_majorantPos_le`, `tsum_lintegral_tTPos_ne_top`, `measurable_tTPos`,
  `measurable_unfoldGPos_pos`, `lintegral_strip_unfoldGPos_ne_top`.
* `natAbs_mod_four_of_pos`, `integral_Ico_tTPos`, `integrableOn_tTPos`, `integral_strip_tTPos`,
  `hasSum_integral_strip_tTPos`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory TauCeti.Multiquadratic
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace TauTrack.RankinSelberg TauTrack.Haberland
open TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.ShimuraKohnen.TwistPosAllD
open TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos

/-! ## The `(n, J)`-family on the strip -/

noncomputable def tTPos (D : ℤ) (hD : Int.IsFundamentalDiscr D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ℂ :=
  hMuOfDPos D.natAbs H p.2 τ * conj (iteratedDeriv lam (tjFPos D hD τ z ((p.1 : ℕ) : ℤ) p.2) 0) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem natAbs_pos_of_pos {D : ℤ} (hDpos : 0 < D) : 0 < D.natAbs := by omega

theorem hasSum_tTPos_J {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z τ : ℍ) (n : ℕ+) :
    HasSum (fun J : ℤ ↦ tTPos D hD H z (n, J) τ)
      ((kdDPos D hD hDpos).termDensityPos H z τ (0, ((n : ℕ) : ℤ))) :=
  hasSum_termDensity_zero_n_pos hD hDpos H z τ ((n : ℕ) : ℤ)

/-- The majorant of the `(n, J)`-term at level `t`. -/
noncomputable def majTPos (t : ℕ) {lam : ℕ} (H : PosPlusCuspForm lam)
    (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ℝ :=
  (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
    (lam.factorial * (Real.sqrt t * Real.exp (π * z.im ^ 2 / (16 * (t : ℝ) * τ.im)) *
      Real.exp (-(π * (p.2 : ℝ) ^ 2 * ((t : ℝ) * τ.im / 4)))) /
      (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam) *
    Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) ^ (p.1 : ℕ)

theorem majTPos_nonneg (t : ℕ) {lam : ℕ} (H : PosPlusCuspForm lam)
    (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : 0 ≤ majTPos t H z p τ := by
  have := z.im_pos
  have := τ.im_pos
  unfold majTPos
  positivity

theorem norm_tTPos_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) :
    ‖tTPos D hD H z p τ‖ ≤ majTPos D.natAbs H z p τ := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have htR : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr (natAbs_pos_of_pos hDpos)
  have hV : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  unfold tTPos majTPos
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hV]
  have hK := norm_iteratedDeriv_tjFPos_le hD hDpos τ.im_pos z lam (n := ((p.1 : ℕ) : ℤ))
    (by exact_mod_cast p.1.pos) p.2
  simp only [UpperHalfPlane.coe_im] at hK
  have hq : Real.exp (-(3 * π * z.im ^ 2 * (((p.1 : ℕ) : ℤ) : ℝ) ^ 2 /
        (4 * (D.natAbs : ℝ) * τ.im))) ≤
      Real.exp (-(3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) ^ (p.1 : ℕ) := by
    have := exp_neg_mul_sq_le_pow
      (b := 3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im)) (by positivity) p.1
    convert this using 3
    push_cast
    ring
  set A := Real.exp (-(3 * π * z.im ^ 2 * (((p.1 : ℕ) : ℤ) : ℝ) ^ 2 /
    (4 * (D.natAbs : ℝ) * τ.im)))
  set B := lam.factorial * (Real.sqrt D.natAbs *
      Real.exp (π * z.im ^ 2 / (16 * (D.natAbs : ℝ) * τ.im)) *
      Real.exp (-(π * (p.2 : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4)))) /
      (π * z.im ^ 2 / (4 * (D.natAbs : ℝ))) ^ lam with hB
  have hB0 : 0 ≤ B := by positivity
  have hK' : ‖iteratedDeriv lam (tjFPos D hD (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ ≤
      B * Real.exp (-(3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) ^ (p.1 : ℕ) := by
    refine hK.trans ?_
    calc lam.factorial * (Real.sqrt D.natAbs * A *
          (Real.exp (π * z.im ^ 2 / (16 * (D.natAbs : ℝ) * τ.im)) *
            Real.exp (-(π * (p.2 : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4))))) /
          (π * z.im ^ 2 / (4 * (D.natAbs : ℝ))) ^ lam
        = B * A := by rw [hB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hB0
  have hh := norm_hMuOfDPos_le D.natAbs H p.2 τ
  calc ‖hMuOfDPos D.natAbs H p.2 τ‖ *
        ‖iteratedDeriv lam (tjFPos D hD (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ *
        τ.im ^ ((lam : ℝ) + 1 / 2)
      = ‖hMuOfDPos D.natAbs H p.2 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
          ‖iteratedDeriv lam (tjFPos D hD (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ := by ring
    _ ≤ (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
          (B * Real.exp (-(3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) ^ (p.1 : ℕ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hh hV) hK' (norm_nonneg _) (by positivity)
    _ = _ := by ring


theorem hasSum_majTPos {t : ℕ} (ht : 0 < t) {lam : ℕ} (H : PosPlusCuspForm lam)
    (z τ : ℍ) :
    HasSum (fun p ↦ majTPos t H z p τ)
      ((‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) * kerBAllD t lam z τ.im *
        (Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) *
          (1 - Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))))⁻¹)) := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hq1 := exp_neg_lt_one (x := 3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im)) (by positivity)
  have hP := hasSum_pow_pnat
    (Real.exp_pos (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im)))).le hq1
  have hJ := (summable_exp_thetaD ht hv).hasSum
  have hS : Summable fun p : ℕ+ × ℤ ↦
      Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) ^ (p.1 : ℕ) *
        Real.exp (-(π * (p.2 : ℝ) ^ 2 * ((t : ℝ) * τ.im / 4))) :=
    Summable.mul_of_nonneg
      (f := fun n : ℕ+ ↦ Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) ^ (n : ℕ))
      (g := fun J : ℤ ↦ Real.exp (-(π * (J : ℝ) ^ 2 * ((t : ℝ) * τ.im / 4))))
      hP.summable hJ.summable
      (fun n ↦ pow_nonneg (Real.exp_pos _).le _) fun J ↦ (Real.exp_pos _).le
  have hprod := HasSum.mul
    (f := fun n : ℕ+ ↦ Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) ^ (n : ℕ))
    (g := fun J : ℤ ↦ Real.exp (-(π * (J : ℝ) ^ 2 * ((t : ℝ) * τ.im / 4)))) hP hJ hS
  have h2 := hprod.mul_left ((‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
    (lam.factorial * (Real.sqrt t * Real.exp (π * z.im ^ 2 / (16 * (t : ℝ) * τ.im))) /
      (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam))
  have hfun : (fun p ↦ majTPos t H z p τ) = fun p : ℕ+ × ℤ ↦ (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) *
      τ.im ^ ((lam : ℝ) + 1 / 2) * (lam.factorial *
        (Real.sqrt t * Real.exp (π * z.im ^ 2 / (16 * (t : ℝ) * τ.im))) /
        (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam) *
      (Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) ^ (p.1 : ℕ) *
        Real.exp (-(π * (p.2 : ℝ) ^ 2 * ((t : ℝ) * τ.im / 4)))) := by
    funext p
    unfold majTPos
    ring
  rw [hfun]
  convert h2 using 1
  unfold kerBAllD
  ring


theorem hasSum_tTPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z τ : ℍ) :
    HasSum (fun p ↦ tTPos D hD H z p τ) ((kdDPos D hD hDpos).unfoldGPos H z τ) := by
  have hs : Summable fun p ↦ tTPos D hD H z p τ :=
    Summable.of_norm_bounded (hasSum_majTPos (natAbs_pos_of_pos hDpos) H z τ).summable
      fun p ↦ norm_tTPos_le hD hDpos H z p τ
  have h := hs.tsum_prod' fun n ↦ (hasSum_tTPos_J hD hDpos H z τ n).summable
  convert hs.hasSum using 1
  rw [h]
  exact tsum_congr fun n ↦ (hasSum_tTPos_J hD hDpos H z τ n).tsum_eq.symm


/-! ## Strip domination and measurability -/

/-- **The uniform majorant, absorbed**: `Σ majTPos ≤ K v² e^{−πv/4}` on all of `ℍ`. -/
theorem exists_majorantPos_le {t : ℕ} (ht : 0 < t) {lam : ℕ}
    (H : PosPlusCuspForm lam) (z : ℍ) :
    ∃ K, 0 ≤ K ∧ ∀ τ : ℍ, (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
      kerBAllD t lam z τ.im *
      (Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) *
        (1 - Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))))⁻¹) ≤
      K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im))) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_hMuPos_sum_le H
  have hy := z.im_pos
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hc : 0 < 11 * π * z.im ^ 2 / (16 * (t : ℝ)) := by positivity
  set K₀ := A * (lam.factorial * Real.sqrt t * (3 + 8 / ((t : ℝ) * π)) *
    (1 + 4 * (t : ℝ) / (3 * π * z.im ^ 2)) /
    (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set M := 2 * lam + 4 with hM
  refine ⟨K₀ * ((M + 2).factorial /
      min (π / 4) (11 * π * z.im ^ 2 / (16 * (t : ℝ))) ^ (M + 2)),
    by have := lt_min (by positivity : 0 < π / 4) hc; positivity, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set w := v + v⁻¹ with hw
  have hw1 : 1 ≤ w := one_le_add_inv hv
  have hvw : v ≤ w := by have := inv_pos.mpr hv; linarith
  have hiw : v⁻¹ ≤ w := by linarith
  set q := Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * v))) with hqdef
  have hx : 0 < 3 * π * z.im ^ 2 / (4 * (t : ℝ) * v) := by positivity
  have hq1 : q < 1 := exp_neg_lt_one hx
  set Θ := ∑' J : ℤ, Real.exp (-(π * (J : ℝ) ^ 2 * ((t : ℝ) * v / 4))) with hΘdef
  have hΘ0 : 0 ≤ Θ := tsum_nonneg fun J ↦ (Real.exp_pos _).le
  have hh := hA τ
  have hV : v ^ ((lam : ℝ) + 1 / 2) ≤ w ^ (lam + 1) := by
    calc v ^ ((lam : ℝ) + 1 / 2) ≤ w ^ ((lam : ℝ) + 1 / 2) :=
          Real.rpow_le_rpow hv.le hvw (by positivity)
      _ ≤ w ^ (((lam + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hw1 (by push_cast; linarith)
      _ = w ^ (lam + 1) := Real.rpow_natCast _ _
  have hΘ : Θ ≤ (3 + 8 / ((t : ℝ) * π)) * w := by
    have h := tsum_exp_sq_int_le (v := (t : ℝ) * v / 4) (by positivity)
    have e : 2 / (π * ((t : ℝ) * v / 4)) = 8 / ((t : ℝ) * π) * v⁻¹ := by field_simp; ring
    have h2 : 8 / ((t : ℝ) * π) * v⁻¹ ≤ 8 / ((t : ℝ) * π) * w :=
      mul_le_mul_of_nonneg_left hiw (by positivity)
    nlinarith
  have hq : (1 - q)⁻¹ ≤ (1 + 4 * (t : ℝ) / (3 * π * z.im ^ 2)) * w := by
    have h := inv_one_sub_exp_neg_le hx
    have e : 1 / (3 * π * z.im ^ 2 / (4 * (t : ℝ) * v)) =
        4 * (t : ℝ) / (3 * π * z.im ^ 2) * v := by field_simp
    have h2 : 4 * (t : ℝ) / (3 * π * z.im ^ 2) * v ≤ 4 * (t : ℝ) / (3 * π * z.im ^ 2) * w :=
      mul_le_mul_of_nonneg_left hvw (by positivity)
    rw [e] at h
    nlinarith
  have hexp : Real.exp (π * z.im ^ 2 / (16 * (t : ℝ) * v)) * q =
      Real.exp (-(11 * π * z.im ^ 2 / (16 * (t : ℝ)) / v)) := by
    rw [hqdef, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hq0 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  have hL1 : (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) :=
    mul_le_mul hh hV (Real.rpow_nonneg hv.le _) (by positivity)
  have hL2 : (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * Θ ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) *
        ((3 + 8 / ((t : ℝ) * π)) * w) :=
    mul_le_mul hL1 hΘ hΘ0 (by positivity)
  have hL3 : (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) *
        ((3 + 8 / ((t : ℝ) * π)) * w) * ((1 + 4 * (t : ℝ) / (3 * π * z.im ^ 2)) * w) :=
    mul_le_mul hL2 hq hq0 (by positivity)
  have hE0 : 0 ≤ lam.factorial * Real.sqrt t / (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam *
      Real.exp (-(11 * π * z.im ^ 2 / (16 * (t : ℝ)) / v)) := by positivity
  calc (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * kerBAllD t lam z v *
        (q * (1 - q)⁻¹)
      = (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ *
          (lam.factorial * Real.sqrt t / (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam *
            (Real.exp (π * z.im ^ 2 / (16 * (t : ℝ) * v)) * q)) := by
        unfold kerBAllD; ring
    _ = (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ *
          (lam.factorial * Real.sqrt t / (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam *
            Real.exp (-(11 * π * z.im ^ 2 / (16 * (t : ℝ)) / v))) := by rw [hexp]
    _ ≤ (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) *
          ((3 + 8 / ((t : ℝ) * π)) * w) * ((1 + 4 * (t : ℝ) / (3 * π * z.im ^ 2)) * w) *
          (lam.factorial * Real.sqrt t / (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam *
            Real.exp (-(11 * π * z.im ^ 2 / (16 * (t : ℝ)) / v))) :=
        mul_le_mul_of_nonneg_right hL3 hE0
    _ = K₀ * (w ^ M * Real.exp (-(π * v / 2)) *
          Real.exp (-(11 * π * z.im ^ 2 / (16 * (t : ℝ)) / v))) := by
        rw [hK₀, hM]; ring
    _ ≤ K₀ * ((M + 2).factorial /
          min (π / 4) (11 * π * z.im ^ 2 / (16 * (t : ℝ))) ^ (M + 2) *
          (v ^ 2 * Real.exp (-(π / 4 * v)))) :=
        mul_le_mul_of_nonneg_left (absorb_le hv hc M) hK₀0
    _ = _ := by ring

theorem measurable_majTPos (t : ℕ) {lam : ℕ} (H : PosPlusCuspForm lam)
    (z : ℍ) (p : ℕ+ × ℤ) : Measurable (majTPos t H z p) := by
  have h0 : Measurable fun τ : ℍ ↦ H.hMu0 τ := (H.continuous_comp 0).measurable
  have h1 : Measurable fun τ : ℍ ↦ H.hMu1 τ := (H.continuous_comp 1).measurable
  have h2 : Measurable fun τ : ℍ ↦ τ.im := UpperHalfPlane.continuous_im.measurable
  unfold majTPos
  fun_prop

/-- **The `(n, J)`-family is absolutely integrable on the strip for every fundamental `0 < D`**:
`Σ_{n, J} ∫_{strip} |F_z(·; n, J)| dμ < ∞`. -/
theorem tsum_lintegral_tTPos_ne_top {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) :
    ∑' p, ∫⁻ τ in strip, ‖tTPos D hD H z p τ‖ₑ ≠ ⊤ := by
  have ht := natAbs_pos_of_pos hDpos
  obtain ⟨K, hK0, hK⟩ := exists_majorantPos_le ht H z
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 (by positivity : 0 < π / 4)) ?_
  calc ∑' p, ∫⁻ τ in strip, ‖tTPos D hD H z p τ‖ₑ
      ≤ ∑' p, ∫⁻ τ in strip, ENNReal.ofReal (majTPos D.natAbs H z p τ) :=
        tsum_le_tsum fun p ↦ lintegral_mono fun τ ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_tTPos_le hD hDpos H z p τ)
    _ = ∫⁻ τ in strip, ∑' p, ENNReal.ofReal (majTPos D.natAbs H z p τ) :=
        (lintegral_tsum fun p ↦
          (measurable_majTPos D.natAbs H z p).ennreal_ofReal.aemeasurable).symm
    _ = ∫⁻ τ in strip, ENNReal.ofReal (∑' p, majTPos D.natAbs H z p τ) := by
        refine lintegral_congr fun τ ↦ ?_
        exact (ENNReal.ofReal_tsum_of_nonneg (majTPos_nonneg D.natAbs H z · τ)
          (hasSum_majTPos ht H z τ).summable).symm
    _ ≤ ∫⁻ τ in strip, ENNReal.ofReal (K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im)))) :=
        lintegral_mono fun τ ↦
          ENNReal.ofReal_le_ofReal ((hasSum_majTPos ht H z τ).tsum_eq ▸ hK τ)


theorem tTPos_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) :
    tTPos D hD H z p τ = hMuOfDPos D.natAbs H p.2 τ *
      conj (rD D * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
        cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (p.2 : ℂ) ^ 2 / 4) * τ) * (rD D / 2) ^ lam *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
          (Real.sqrt D.natAbs * p.2 / 2) τ.im) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  unfold tTPos
  rw [iteratedDeriv_tjFPos hD hDpos]
  rfl

theorem measurable_tTPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) (p : ℕ+ × ℤ) :
    Measurable (tTPos D hD H z p) := by
  have h1 : Measurable (hMuOfDPos D.natAbs H p.2) := measurable_hMuOfDPos D.natAbs H p.2
  have h2 : Measurable fun τ : ℍ ↦ τ.im := UpperHalfPlane.continuous_im.measurable
  have h3 : Measurable fun τ : ℍ ↦ (τ : ℂ) := UpperHalfPlane.continuous_coe.measurable
  have h4 : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have h5 : Measurable fun τ : ℍ ↦
      dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
        (Real.sqrt D.natAbs * p.2 / 2) τ.im :=
    (measurable_dKer _ _ _ _).comp h2
  have e : tTPos D hD H z p = fun τ : ℍ ↦ hMuOfDPos D.natAbs H p.2 τ *
      conj (rD D * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
        cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (p.2 : ℂ) ^ 2 / 4) * τ) * (rD D / 2) ^ lam *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
          (Real.sqrt D.natAbs * p.2 / 2) τ.im) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := funext (tTPos_eq hD hDpos H z p)
  rw [e]
  fun_prop


theorem measurable_unfoldGPos_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) :
    Measurable ((kdDPos D hD hDpos).unfoldGPos H z) := by
  let e : ℕ ≃ ℕ+ × ℤ := (Denumerable.eqv (ℕ+ × ℤ)).symm
  refine measurable_of_tendsto_metrizable
    (f := fun N τ ↦ ∑ k ∈ Finset.range N, tTPos D hD H z (e k) τ)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦ measurable_tTPos hD hDpos H z (e k))
    (tendsto_pi_nhds.mpr fun τ ↦ ?_)
  exact ((e.hasSum_iff).mpr (hasSum_tTPos hD hDpos H z τ)).tendsto_sum_nat

theorem lintegral_strip_unfoldGPos_ne_top {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) {lam : ℕ} (H : PosPlusCuspForm lam)
    (z : ℍ) : ∫⁻ τ in strip, ‖(kdDPos D hD hDpos).unfoldGPos H z τ‖ₑ ≠ ⊤ := by
  have ht := natAbs_pos_of_pos hDpos
  obtain ⟨K, hK0, hK⟩ := exists_majorantPos_le ht H z
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 (by positivity : 0 < π / 4)) ?_
  refine lintegral_mono fun τ ↦ ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : ‖(kdDPos D hD hDpos).unfoldGPos H z τ‖ ≤
      (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) * kerBAllD D.natAbs lam z τ.im *
        (Real.exp (-(3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) *
          (1 - Real.exp (-(3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))))⁻¹) := by
    rw [← (hasSum_tTPos hD hDpos H z τ).tsum_eq]
    exact tsum_of_norm_bounded (hasSum_majTPos ht H z τ)
      (fun p ↦ norm_tTPos_le hD hDpos H z p τ)
  exact hle.trans (hK τ)

/-! ## The `u`-integral -/

theorem natAbs_mod_four_of_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    D.natAbs % 4 = 0 ∨ D.natAbs % 4 = 1 := by
  have h4 := hD.emod_four_eq_zero_or_one
  have ht : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hDpos.le
  omega

/-- **The `u`-integral of the `(n, J)`-term for every negative fundamental `0 < D`**. -/
theorem integral_Ico_tTPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) (p : ℕ+ × ℤ) {v : ℝ} (hv : 0 < v) :
    ∫ x in Set.Ico (0 : ℝ) 1, tTPos D hD H z p (pt x hv) =
      H.coeff (D.natAbs * p.2.natAbs ^ 2) *
        conj (rD D * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
          cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) * (rD D / 2) ^ lam *
          dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
            (Real.sqrt D.natAbs * p.2 / 2) v) *
        ((Real.exp (-(4 * π * (Real.sqrt D.natAbs * (p.2 : ℝ) / 2) ^ 2 * v)) *
          v ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  set A := rD D * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
    cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) * (rD D / 2) ^ lam *
    dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
      (Real.sqrt D.natAbs * p.2 / 2) v with hA
  have hpt : ∀ x : ℝ, tTPos D hD H z p (pt x hv) =
      (hMuOfDPos D.natAbs H p.2 (pt x hv) *
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * (p.2 : ℂ) ^ 2 / 4) * x))) *
      (conj A * ((Real.exp (-(2 * π * ((D.natAbs : ℝ) * (p.2 : ℝ) ^ 2 / 4) * v)) *
        v ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    intro x
    rw [tTPos_eq hD hDpos, im_pt, coe_pt]
    have e : rD D * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
        cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (p.2 : ℂ) ^ 2 / 4) * ((x : ℂ) + v * I)) *
        (rD D / 2) ^ lam *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
          (Real.sqrt D.natAbs * p.2 / 2) v =
        A * cexp (2 * π * I * ((D.natAbs : ℂ) * (p.2 : ℂ) ^ 2 / 4) * ((x : ℂ) + v * I)) := by
      rw [hA]; ring
    rw [e, map_mul, conj_cexp_t_sq_mul]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ hpt x), integral_mul_const,
    integral_Ico_hMuOfDPos_mul (natAbs_mod_four_of_pos hD hDpos) H hv p.2]
  have hsq : Real.sqrt D.natAbs ^ 2 = (D.natAbs : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hE : Real.exp (-(2 * π * ((D.natAbs : ℝ) * (p.2 : ℝ) ^ 2 / 4) * v)) *
      Real.exp (-(2 * π * ((D.natAbs : ℝ) * (p.2 : ℝ) ^ 2 / 4) * v)) =
      Real.exp (-(4 * π * (Real.sqrt D.natAbs * (p.2 : ℝ) / 2) ^ 2 * v)) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, mul_pow, hsq]
    ring
  rw [← hE]
  push_cast
  ring


/-! ## The strip integral of each `(n, J)`-term -/

theorem integrableOn_tTPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam)
    (z : ℍ) (p : ℕ+ × ℤ) : IntegrableOn (tTPos D hD H z p) strip :=
  ⟨(measurable_tTPos hD hDpos H z p).aestronglyMeasurable,
    lt_of_le_of_lt (le_tsum (fun p ↦ ∫⁻ τ in strip, ‖tTPos D hD H z p τ‖ₑ) p)
      (lt_top_iff_ne_top.mpr (tsum_lintegral_tTPos_ne_top hD hDpos H z))⟩

/-- **The strip integral of the `(n, J)`-term for every negative fundamental `0 < D`**:
`∫_{strip} F_z(·; n, J) dμ = c(|D|J²) \overline{i√|D| χ_D(n) e(Jxn) (√|D|/2)^λ}` times
`\overline{V_λ(y, yn/√|D|, √|D|J/2)}`. -/
theorem integral_strip_tTPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam)
    (z : ℍ) (p : ℕ+ × ℤ) :
    ∫ τ in strip, tTPos D hD H z p τ = H.coeff (D.natAbs * p.2.natAbs ^ 2) *
      conj (rD D * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
        cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) * (rD D / 2) ^ lam) *
      conj (vKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
        (Real.sqrt D.natAbs * p.2 / 2)) := by
  rw [integral_strip_iterated _ (integrableOn_tTPos hD hDpos H z p)]
  have hin : ∀ y ∈ Set.Ioi (0 : ℝ),
      ∫ x in Set.Ico (0 : ℝ) 1, planeIntegrand (tTPos D hD H z p) (x, y) =
      H.coeff (D.natAbs * p.2.natAbs ^ 2) *
        conj (rD D * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
          cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) * (rD D / 2) ^ lam) *
        conj (((y ^ ((lam : ℝ) - 3 / 2) *
          Real.exp (-(4 * π * (Real.sqrt D.natAbs * (p.2 : ℝ) / 2) ^ 2 * y)) : ℝ) : ℂ) *
          dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
            (Real.sqrt D.natAbs * p.2 / 2) y) := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ planeIntegrand_pt _ x hy'),
      integral_const_mul, integral_Ico_tTPos hD hDpos H z p hy']
    have hr : y ^ ((lam : ℝ) + 1 / 2) = y ^ ((lam : ℝ) - 3 / 2) * y ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hy']
      norm_num
      ring_nf
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy'.ne'
    rw [hr]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_const_mul, integral_conj]
  rfl

/-! ## The strip-integral family sums to the strip integral of `unfoldGPos` -/

theorem hasSum_integral_strip_tTPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (H : PosPlusCuspForm lam) (z : ℍ) :
    HasSum (fun p ↦ ∫ τ in strip, tTPos D hD H z p τ)
      (∫ τ in strip, (kdDPos D hD hDpos).unfoldGPos H z τ) := by
  have hfin := tsum_lintegral_tTPos_ne_top hD hDpos H z
  have hsum : Summable fun p ↦ ∫ τ in strip, tTPos D hD H z p τ := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun p ↦ ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (integrableOn_tTPos hD hDpos H z p).2.ne
      (eNorm_integral_le_lintegral_eNorm _)
  have hint : ∫ τ in strip, (kdDPos D hD hDpos).unfoldGPos H z τ =
      ∑' p, ∫ τ in strip, tTPos D hD H z p τ := by
    rw [← integral_tsum (fun p ↦ (measurable_tTPos hD hDpos H z p).aestronglyMeasurable) hfin]
    exact setIntegral_congr_fun measurableSet_strip fun τ _ ↦
      (hasSum_tTPos hD hDpos H z τ).tsum_eq.symm
  rw [hint]
  exact hsum.hasSum

end TauTrack.ShimuraKohnen
