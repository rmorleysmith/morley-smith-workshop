module

public import TauTrack.ShimuraKohnen.LiftZeroAllD
public import TauTrack.ShimuraKohnen.LiftFourierM3

/-!
# Phase C.2: the `(n, J)`-family, strip domination, `u`-integral and strip integral for all `D < 0`

Mirrors `LiftFourierM3.lean` uniformly for every negative fundamental discriminant `D < 0`
(`hD : Int.IsFundamentalDiscr D`, `hDneg : D < 0`), generic weight `lam : ℕ`, and plus-space cusp
form `H : PlusCuspForm ((lam : ℤ) + 1)`.

* **The `(n, J)`-family.** `tTAllD` (`h_{(|D|·J) mod 2}(τ) \overline{∂_s^λ T_J|₀} v^{λ+½}` on
  `ℕ+ × ℤ`), `kerBAllD`, `majTAllD`, `norm_tTAllD_le`, `hasSum_majTAllD`, `hasSum_tTAllD`,
  `exists_majorantAllD_le` (absorbing with `11πy² / (16|D|)`), **`tsum_lintegral_tTAllD_ne_top`**,
  `measurable_tTAllD`, `measurable_unfoldG_allD`, `lintegral_strip_unfoldG_allD_ne_top`, and
  unconditional unfolding **`shkLiftAllD_eq_strip`**.
* **The unified `u`-integral.** `natAbs_mod_four_of_neg`, **`integral_Ico_hMuOfD_mul`**
  (orthogonality picks `c(|D| J²)` uniformly for both odd and even `D < 0` and all `J : ℤ`),
  and **`integral_Ico_tTAllD`**.
* **The strip integral.** `integrableOn_tTAllD` and **`integral_strip_tTAllD`**, landing in
  `VIntegral.vKer` at `w₀ = yn / √|D|`, `j = √|D| J / 2`.

No named inputs.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory TauCeti.Multiquadratic
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace TauTrack.RankinSelberg TauTrack.Haberland
open TauTrack.ShimuraKohnen.MinusThree (exists_norm_hMu_sum_le integral_Ico_hMu1_mul)

/-! ## The `(n, J)`-family on the strip -/

/-- **The `(n, J)`-term of `(kdD D hD hDneg).unfoldG`**:
`F_z(τ; n, J) = h_{(|D|·J) mod 2}(τ) \overline{∂_s^λ T_J|₀} v^{λ+½}`. -/
noncomputable def tTAllD (D : ℤ) (hD : Int.IsFundamentalDiscr D)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ℂ :=
  hMuOfD D.natAbs H p.2 τ * conj (iteratedDeriv lam (tjFD D hD τ z ((p.1 : ℕ) : ℤ) p.2) 0) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem hasSum_tTAllD_J {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (z τ : ℍ) (n : ℕ+) :
    HasSum (fun J : ℤ ↦ tTAllD D hD H z (n, J) τ)
      ((kdD D hD hDneg).termDensity H z τ (0, ((n : ℕ) : ℤ))) :=
  hasSum_termDensity_zero_n_allD hD hDneg H z τ ((n : ℕ) : ℤ)

/-- The `n`-free kernel factor of the uniform `D < 0` majorant at `t = |D|`. -/
noncomputable def kerBAllD (t : ℕ) (lam : ℕ) (z : ℍ) (v : ℝ) : ℝ :=
  lam.factorial * (Real.sqrt t * Real.exp (π * z.im ^ 2 / (16 * (t : ℝ) * v)) *
    ∑' J : ℤ, Real.exp (-(π * (J : ℝ) ^ 2 * ((t : ℝ) * v / 4)))) /
    (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam

/-- The majorant of the `(n, J)`-term at level `t = |D|`. -/
noncomputable def majTAllD (t : ℕ) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))
    (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ℝ :=
  (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
    (lam.factorial * (Real.sqrt t * Real.exp (π * z.im ^ 2 / (16 * (t : ℝ) * τ.im)) *
      Real.exp (-(π * (p.2 : ℝ) ^ 2 * ((t : ℝ) * τ.im / 4)))) /
      (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam) *
    Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) ^ (p.1 : ℕ)

theorem majTAllD_nonneg (t : ℕ) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))
    (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : 0 ≤ majTAllD t H z p τ := by
  have := z.im_pos
  have := τ.im_pos
  unfold majTAllD
  positivity

theorem norm_tTAllD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) :
    ‖tTAllD D hD H z p τ‖ ≤ majTAllD D.natAbs H z p τ := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have htR : (0 : ℝ) < (D.natAbs : ℝ) := Nat.cast_pos.mpr (natAbs_pos_of_neg hD hDneg)
  have hV : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  unfold tTAllD majTAllD
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hV]
  have hK := norm_iteratedDeriv_tjFD_le hD hDneg τ.im_pos z lam (n := ((p.1 : ℕ) : ℤ))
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
  have hK' : ‖iteratedDeriv lam (tjFD D hD (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ ≤
      B * Real.exp (-(3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) ^ (p.1 : ℕ) := by
    refine hK.trans ?_
    calc lam.factorial * (Real.sqrt D.natAbs * A *
          (Real.exp (π * z.im ^ 2 / (16 * (D.natAbs : ℝ) * τ.im)) *
            Real.exp (-(π * (p.2 : ℝ) ^ 2 * ((D.natAbs : ℝ) * τ.im / 4))))) /
          (π * z.im ^ 2 / (4 * (D.natAbs : ℝ))) ^ lam
        = B * A := by rw [hB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hB0
  have hh := norm_hMuOfD_le D.natAbs H p.2 τ
  calc ‖hMuOfD D.natAbs H p.2 τ‖ *
        ‖iteratedDeriv lam (tjFD D hD (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ *
        τ.im ^ ((lam : ℝ) + 1 / 2)
      = ‖hMuOfD D.natAbs H p.2 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
          ‖iteratedDeriv lam (tjFD D hD (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ := by ring
    _ ≤ (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
          (B * Real.exp (-(3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) ^ (p.1 : ℕ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hh hV) hK' (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem hasSum_majTAllD {t : ℕ} (ht : 0 < t) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))
    (z τ : ℍ) :
    HasSum (fun p ↦ majTAllD t H z p τ)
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
  have hfun : (fun p ↦ majTAllD t H z p τ) = fun p : ℕ+ × ℤ ↦ (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) *
      τ.im ^ ((lam : ℝ) + 1 / 2) * (lam.factorial *
        (Real.sqrt t * Real.exp (π * z.im ^ 2 / (16 * (t : ℝ) * τ.im))) /
        (π * z.im ^ 2 / (4 * (t : ℝ))) ^ lam) *
      (Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) ^ (p.1 : ℕ) *
        Real.exp (-(π * (p.2 : ℝ) ^ 2 * ((t : ℝ) * τ.im / 4)))) := by
    funext p
    unfold majTAllD
    ring
  rw [hfun]
  convert h2 using 1
  unfold kerBAllD
  ring

theorem hasSum_tTAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (z τ : ℍ) :
    HasSum (fun p ↦ tTAllD D hD H z p τ) ((kdD D hD hDneg).unfoldG H z τ) := by
  have hs : Summable fun p ↦ tTAllD D hD H z p τ :=
    Summable.of_norm_bounded (hasSum_majTAllD (natAbs_pos_of_neg hD hDneg) H z τ).summable
      fun p ↦ norm_tTAllD_le hD hDneg H z p τ
  have h := hs.tsum_prod' fun n ↦ (hasSum_tTAllD_J hD hDneg H z τ n).summable
  convert hs.hasSum using 1
  rw [h]
  exact tsum_congr fun n ↦ (hasSum_tTAllD_J hD hDneg H z τ n).tsum_eq.symm

/-! ## Strip domination and measurability -/

/-- **The uniform majorant, absorbed**: `Σ majTAllD ≤ K v² e^{−πv/4}` on all of `ℍ`. -/
theorem exists_majorantAllD_le {t : ℕ} (ht : 0 < t) {lam : ℕ}
    (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    ∃ K, 0 ≤ K ∧ ∀ τ : ℍ, (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
      kerBAllD t lam z τ.im *
      (Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))) *
        (1 - Real.exp (-(3 * π * z.im ^ 2 / (4 * (t : ℝ) * τ.im))))⁻¹) ≤
      K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im))) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_hMu_sum_le H hk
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

theorem measurable_majTAllD (t : ℕ) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))
    (z : ℍ) (p : ℕ+ × ℤ) : Measurable (majTAllD t H z p) := by
  have h0 : Measurable fun τ : ℍ ↦ H.hMu0 τ := (continuous_hMu0 H).measurable
  have h1 : Measurable fun τ : ℍ ↦ H.hMu1 τ := (continuous_hMu1 H).measurable
  have h2 : Measurable fun τ : ℍ ↦ τ.im := UpperHalfPlane.continuous_im.measurable
  unfold majTAllD
  fun_prop

/-- **The `(n, J)`-family is absolutely integrable on the strip for every fundamental `D < 0`**:
`Σ_{n, J} ∫_{strip} |F_z(·; n, J)| dμ < ∞`. -/
theorem tsum_lintegral_tTAllD_ne_top {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    ∑' p, ∫⁻ τ in strip, ‖tTAllD D hD H z p τ‖ₑ ≠ ⊤ := by
  have ht := natAbs_pos_of_neg hD hDneg
  obtain ⟨K, hK0, hK⟩ := exists_majorantAllD_le ht H hk z
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 (by positivity : 0 < π / 4)) ?_
  calc ∑' p, ∫⁻ τ in strip, ‖tTAllD D hD H z p τ‖ₑ
      ≤ ∑' p, ∫⁻ τ in strip, ENNReal.ofReal (majTAllD D.natAbs H z p τ) :=
        tsum_le_tsum fun p ↦ lintegral_mono fun τ ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_tTAllD_le hD hDneg H z p τ)
    _ = ∫⁻ τ in strip, ∑' p, ENNReal.ofReal (majTAllD D.natAbs H z p τ) :=
        (lintegral_tsum fun p ↦
          (measurable_majTAllD D.natAbs H z p).ennreal_ofReal.aemeasurable).symm
    _ = ∫⁻ τ in strip, ENNReal.ofReal (∑' p, majTAllD D.natAbs H z p τ) := by
        refine lintegral_congr fun τ ↦ ?_
        exact (ENNReal.ofReal_tsum_of_nonneg (majTAllD_nonneg D.natAbs H z · τ)
          (hasSum_majTAllD ht H z τ).summable).symm
    _ ≤ ∫⁻ τ in strip, ENNReal.ofReal (K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im)))) :=
        lintegral_mono fun τ ↦
          ENNReal.ofReal_le_ofReal ((hasSum_majTAllD ht H z τ).tsum_eq ▸ hK τ)

theorem tTAllD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) :
    tTAllD D hD H z p τ = hMuOfD D.natAbs H p.2 τ *
      conj (rD D * I * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
        cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (p.2 : ℂ) ^ 2 / 4) * τ) * (rD D / 2) ^ lam *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
          (Real.sqrt D.natAbs * p.2 / 2) τ.im) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  unfold tTAllD
  rw [iteratedDeriv_tjFD hD hDneg]
  rfl

theorem measurable_tTAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ) :
    Measurable (tTAllD D hD H z p) := by
  have h1 : Measurable (hMuOfD D.natAbs H p.2) := measurable_hMuOfD D.natAbs H p.2
  have h2 : Measurable fun τ : ℍ ↦ τ.im := UpperHalfPlane.continuous_im.measurable
  have h3 : Measurable fun τ : ℍ ↦ (τ : ℂ) := UpperHalfPlane.continuous_coe.measurable
  have h4 : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have h5 : Measurable fun τ : ℍ ↦
      dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
        (Real.sqrt D.natAbs * p.2 / 2) τ.im :=
    (measurable_dKer _ _ _ _).comp h2
  have e : tTAllD D hD H z p = fun τ : ℍ ↦ hMuOfD D.natAbs H p.2 τ *
      conj (rD D * I * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
        cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        cexp (2 * π * I * ((D.natAbs : ℂ) * (p.2 : ℂ) ^ 2 / 4) * τ) * (rD D / 2) ^ lam *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
          (Real.sqrt D.natAbs * p.2 / 2) τ.im) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := funext (tTAllD_eq hD hDneg H z p)
  rw [e]
  fun_prop

theorem measurable_unfoldG_allD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (z : ℍ) :
    Measurable ((kdD D hD hDneg).unfoldG H z) := by
  let e : ℕ ≃ ℕ+ × ℤ := (Denumerable.eqv (ℕ+ × ℤ)).symm
  refine measurable_of_tendsto_metrizable
    (f := fun N τ ↦ ∑ k ∈ Finset.range N, tTAllD D hD H z (e k) τ)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦ measurable_tTAllD hD hDneg H z (e k))
    (tendsto_pi_nhds.mpr fun τ ↦ ?_)
  exact ((e.hasSum_iff).mpr (hasSum_tTAllD hD hDneg H z τ)).tendsto_sum_nat

theorem lintegral_strip_unfoldG_allD_ne_top {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDneg : D < 0) {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1))
    (z : ℍ) : ∫⁻ τ in strip, ‖(kdD D hD hDneg).unfoldG H z τ‖ₑ ≠ ⊤ := by
  have ht := natAbs_pos_of_neg hD hDneg
  obtain ⟨K, hK0, hK⟩ := exists_majorantAllD_le ht H hk z
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 (by positivity : 0 < π / 4)) ?_
  refine lintegral_mono fun τ ↦ ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : ‖(kdD D hD hDneg).unfoldG H z τ‖ ≤
      (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) * kerBAllD D.natAbs lam z τ.im *
        (Real.exp (-(3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))) *
          (1 - Real.exp (-(3 * π * z.im ^ 2 / (4 * (D.natAbs : ℝ) * τ.im))))⁻¹) := by
    rw [← (hasSum_tTAllD hD hDneg H z τ).tsum_eq]
    exact tsum_of_norm_bounded (hasSum_majTAllD ht H z τ)
      (fun p ↦ norm_tTAllD_le hD hDneg H z p τ)
  exact hle.trans (hK τ)

/-- **Unconditional unfolding for every negative fundamental discriminant `D < 0`**:
`Φ_D(z) = (2y / √|D|) ∫_{strip} G_z dμ`. -/
theorem shkLiftAllD_eq_strip {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    (kdD D hD hDneg).shkLift H z =
      ((2 * z.im / Real.sqrt D.natAbs : ℝ) : ℂ) *
        ∫ τ in strip, (kdD D hD hDneg).unfoldG H z τ :=
  (kdD D hD hDneg).shkLift_eq_strip H hk z (measurable_unfoldG_allD hD hDneg H z)
    (lintegral_strip_unfoldG_allD_ne_top hD hDneg H hk z)

/-! ## The unified `u`-integral: orthogonality picks `c(|D| J²)` for all `D < 0` and `J : ℤ` -/

theorem natAbs_mod_four_of_neg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) :
    D.natAbs % 4 = 0 ∨ D.natAbs % 4 = 3 := by
  have h4 := hD.emod_four_eq_zero_or_one
  have ht : (D.natAbs : ℤ) = -D := by
    have := Int.ofNat_natAbs_of_nonpos hDneg.le
    omega
  omega

/-- **Unified `u`-integral for every `t` with `t ≡ 0, 3 (mod 4)` and every `J : ℤ`**:
`∫₀¹ h_{(t·J) mod 2}(u + iv) e(−tJ²u/4) du = c(tJ²) e^{−πtJ²v/2}`. -/
theorem integral_Ico_hMuOfD_mul {t : ℕ} (ht : t % 4 = 0 ∨ t % 4 = 3)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) {v : ℝ} (hv : 0 < v) (J : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, hMuOfD t H J (pt x hv) *
        cexp (-(2 * π * I * ((t : ℂ) * (J : ℂ) ^ 2 / 4) * x)) =
      H.coeff ((t : ℤ) * J ^ 2) * Real.exp (-(2 * π * ((t : ℝ) * (J : ℝ) ^ 2 / 4) * v)) := by
  by_cases hev : Even ((t : ℤ) * J)
  · have h4 : ∃ m : ℤ, (t : ℤ) * J ^ 2 = 4 * m := by
      rcases ht with ht0 | ht3
      · refine ⟨((t / 4 : ℕ) : ℤ) * J ^ 2, ?_⟩
        have : (t : ℤ) = 4 * ((t / 4 : ℕ) : ℤ) := by omega
        rw [this]; ring
      · rcases Int.even_or_odd J with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(t : ℤ) * k ^ 2, by ring⟩
        · exfalso
          obtain ⟨m, hm⟩ := hev
          set q : ℤ := 2 * ((t / 4 : ℕ) : ℤ) * (2 * k + 1) + 3 * k + 1
          have hodd : (t : ℤ) * (2 * k + 1) = 2 * q + 1 := by
            have ht' : (t : ℤ) = 4 * ((t / 4 : ℕ) : ℤ) + 3 := by omega
            simp only [q, ht']
            ring
          omega
    obtain ⟨m, hm⟩ := h4
    have hexpC : ((t : ℂ) * (J : ℂ) ^ 2 / 4 : ℂ) = (m : ℂ) := by
      have hmC : (t : ℂ) * (J : ℂ) ^ 2 = 4 * (m : ℂ) := by exact_mod_cast hm
      rw [hmC]; ring
    have hexpR : ((t : ℝ) * (J : ℝ) ^ 2 / 4 : ℝ) = (m : ℝ) := by
      have hmR : (t : ℝ) * (J : ℝ) ^ 2 = 4 * (m : ℝ) := by exact_mod_cast hm
      rw [hmR]; ring
    have hh : ∀ x : ℝ, hMuOfD t H J (pt x hv) = H.hMu0 (pt x hv) := fun x ↦ by
      unfold hMuOfD; exact ite_eq_left hev
    simp only [hh, coe_pt, hexpC, hexpR, hm]
    exact integral_Ico_hMu0_mul H hv m
  · have ht3 : t % 4 = 3 := by
      rcases ht with ht0 | ht3
      · exfalso
        exact hev ⟨((t / 2 : ℕ) : ℤ) * J, by
          have : (t : ℤ) = 2 * ((t / 2 : ℕ) : ℤ) := by omega
          rw [this]; ring⟩
      · exact ht3
    have hJodd : Odd J := by
      rcases Int.even_or_odd J with ⟨k, rfl⟩ | hodd
      · exact absurd ⟨(t : ℤ) * k, by ring⟩ hev
      · exact hodd
    obtain ⟨k, rfl⟩ := hJodd
    set m : ℤ := ((t / 4 : ℕ) : ℤ) * (2 * k + 1) ^ 2 + 3 * k ^ 2 + 3 * k
    have hm : (t : ℤ) * (2 * k + 1) ^ 2 = 4 * m + 3 := by
      have ht' : (t : ℤ) = 4 * ((t / 4 : ℕ) : ℤ) + 3 := by omega
      simp only [m, ht']
      ring
    have hexpC : ((t : ℂ) * ((2 * k + 1 : ℤ) : ℂ) ^ 2 / 4 : ℂ) = (m : ℂ) + 3 / 4 := by
      have hmC : (t : ℂ) * ((2 * k + 1 : ℤ) : ℂ) ^ 2 = 4 * (m : ℂ) + 3 := by exact_mod_cast hm
      rw [hmC]; ring
    have hexpR : ((t : ℝ) * ((2 * k + 1 : ℤ) : ℝ) ^ 2 / 4 : ℝ) = (m : ℝ) + 3 / 4 := by
      have hmR : (t : ℝ) * ((2 * k + 1 : ℤ) : ℝ) ^ 2 = 4 * (m : ℝ) + 3 := by exact_mod_cast hm
      rw [hmR]; ring
    have hh : ∀ x : ℝ, hMuOfD t H (2 * k + 1) (pt x hv) = H.hMu1 (pt x hv) := fun x ↦ by
      unfold hMuOfD; exact ite_eq_right hev
    simp only [hh, coe_pt, hexpC, hexpR, hm]
    exact integral_Ico_hMu1_mul H hv m

theorem conj_cexp_t_sq_mul (t : ℕ) (J : ℤ) (x v : ℝ) :
    conj (cexp (2 * π * I * ((t : ℂ) * (J : ℂ) ^ 2 / 4) * ((x : ℂ) + v * I))) =
      cexp (-(2 * π * I * ((t : ℂ) * (J : ℂ) ^ 2 / 4) * x)) *
        ((Real.exp (-(2 * π * ((t : ℝ) * (J : ℝ) ^ 2 / 4) * v)) : ℝ) : ℂ) := by
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_pow,
    map_intCast, map_natCast, map_ofNat]
  push_cast
  linear_combination (2 * π * ((t : ℂ) * (J : ℂ) ^ 2 / 4) * v) * I_sq

/-- **The `u`-integral of the `(n, J)`-term for every negative fundamental `D < 0`**. -/
theorem integral_Ico_tTAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ) {v : ℝ} (hv : 0 < v) :
    ∫ x in Set.Ico (0 : ℝ) 1, tTAllD D hD H z p (pt x hv) =
      H.coeff ((D.natAbs : ℤ) * p.2 ^ 2) *
        conj (rD D * I * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
          cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) * (rD D / 2) ^ lam *
          dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
            (Real.sqrt D.natAbs * p.2 / 2) v) *
        ((Real.exp (-(4 * π * (Real.sqrt D.natAbs * (p.2 : ℝ) / 2) ^ 2 * v)) *
          v ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  set A := rD D * I * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
    cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) * (rD D / 2) ^ lam *
    dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
      (Real.sqrt D.natAbs * p.2 / 2) v with hA
  have hpt : ∀ x : ℝ, tTAllD D hD H z p (pt x hv) =
      (hMuOfD D.natAbs H p.2 (pt x hv) *
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * (p.2 : ℂ) ^ 2 / 4) * x))) *
      (conj A * ((Real.exp (-(2 * π * ((D.natAbs : ℝ) * (p.2 : ℝ) ^ 2 / 4) * v)) *
        v ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    intro x
    rw [tTAllD_eq hD hDneg, im_pt, coe_pt]
    have e : rD D * I * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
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
    integral_Ico_hMuOfD_mul (natAbs_mod_four_of_neg hD hDneg) H hv]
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

theorem integrableOn_tTAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1))
    (z : ℍ) (p : ℕ+ × ℤ) : IntegrableOn (tTAllD D hD H z p) strip :=
  ⟨(measurable_tTAllD hD hDneg H z p).aestronglyMeasurable,
    lt_of_le_of_lt (le_tsum (fun p ↦ ∫⁻ τ in strip, ‖tTAllD D hD H z p τ‖ₑ) p)
      (lt_top_iff_ne_top.mpr (tsum_lintegral_tTAllD_ne_top hD hDneg H hk z))⟩

/-- **The strip integral of the `(n, J)`-term for every negative fundamental `D < 0`**:
`∫_{strip} F_z(·; n, J) dμ = c(|D|J²) \overline{i√|D| χ_D(n) e(Jxn) (√|D|/2)^λ}` times
`\overline{V_λ(y, yn/√|D|, √|D|J/2)}`. -/
theorem integral_strip_tTAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (hk : Even ((lam : ℤ) + 1))
    (z : ℍ) (p : ℕ+ × ℤ) :
    ∫ τ in strip, tTAllD D hD H z p τ = H.coeff ((D.natAbs : ℤ) * p.2 ^ 2) *
      conj (rD D * I * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
        cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) * (rD D / 2) ^ lam) *
      conj (vKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
        (Real.sqrt D.natAbs * p.2 / 2)) := by
  rw [integral_strip_iterated _ (integrableOn_tTAllD hD hDneg H hk z p)]
  have hin : ∀ y ∈ Set.Ioi (0 : ℝ),
      ∫ x in Set.Ico (0 : ℝ) 1, planeIntegrand (tTAllD D hD H z p) (x, y) =
      H.coeff ((D.natAbs : ℤ) * p.2 ^ 2) *
        conj (rD D * I * (fundamentalDiscriminantChar D hD ((p.1 : ℕ) : ℤ) : ℂ) *
          cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) * (rD D / 2) ^ lam) *
        conj (((y ^ ((lam : ℝ) - 3 / 2) *
          Real.exp (-(4 * π * (Real.sqrt D.natAbs * (p.2 : ℝ) / 2) ^ 2 * y)) : ℝ) : ℂ) *
          dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt D.natAbs)
            (Real.sqrt D.natAbs * p.2 / 2) y) := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ planeIntegrand_pt _ x hy'),
      integral_const_mul, integral_Ico_tTAllD hD hDneg H z p hy']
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

end TauTrack.ShimuraKohnen
