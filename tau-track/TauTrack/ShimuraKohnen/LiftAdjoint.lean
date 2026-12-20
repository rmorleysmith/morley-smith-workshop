module

public import TauTrack.ShimuraKohnen.CentralNonvanishing
public import TauTrack.ShimuraKohnen.LiftWitnessTwelve

/-!
# Stage (c) of Kohnen–Zagier at `D = −4`: the adjoint of the lift, and item 4 reduced to (d)

Let `Φ = shkLift H` be the twisted lift `S⁺_{λ+½} → S_{2λ}` (`LiftIntegral`), with kernel
`√v K_μ(τ, z)` (`twKerV`). Round 11, items 2–4.

**Bounds uniform in `z`.** `tsum_gauss3_eq`, `tsum_gauss3_le`
(`Σ_{ℤ³} e^{−δ(a² + b² + c²)} = (Σ_ℤ e^{−δn²})³ ≤ (3 + 2/δ)³`); `majK_le`
(`K(z) ≤ 14 + 5y²` on `|x| ≤ ½`, `y ≥ ½`); `kerC`, **`norm_twKer_le_kerC`**
(`|K_μ(τ, z)| ≤ kerC λ y` on `Im τ ≥ ½`), `kerC_le` (`kerC λ y ≤ λ! e^{32/π} 1400³ y⁶`): the kernel
bound of `TwistPoisson.norm_twKer_le` made explicit and polynomial in `Im z`.
**`exists_norm_cuspForm_le_exp`**: `|f(z)| ≤ C e^{−2πy}` on `Im z ≥ ½` for a level-one cusp
form of weight `k ≥ 0` (Mathlib's `CuspFormClass.exp_decay_atImInfty` near `i∞`,
`CuspFormClass.exists_bound` below). `kerC_mul_norm_le`, `norm_liftDensity_le_kerC`.

**Joint continuity.** `continuous_kerTerm`, **`continuous_twKer_prod`** (`(τ, z) ↦ K_μ(τ, z)` on
`ℍ × ℍ`: uniform convergence on `{Im τ > 4v₀, Im z > y₀, K(z) < M}`), `continuous_twKerV_prod`,
`continuous_liftDensity_prod`.

**Stage (c).** `adjMu`: `(Φ*f)_μ(τ) = ∫_{𝒟ᵒ} √v K_μ(τ, z) f(z) y^{2λ} dμ(z)`,
`integrableOn_adjMu`, and **`lift_adjoint`**:
`∫_{𝒟ᵒ} Φh · f̄ · y^{2λ} dμ = ∫_{𝒟ᵒ} Σ_μ h_μ \overline{(Φ*f)_μ} v^{λ+½} dμ`, i.e.
`⟨Φh, f⟩ = 4^{λ+½}⟨h, Φ*f⟩` in the normalisations of `petOne`, `plusPet` (Fubini on `𝒟ᵒ × 𝒟ᵒ`;
the integrand is continuous and bounded, `vol(𝒟) < ∞`).

**Stage (d), seeds.** `discrim_zero_four`, `wM4_zero_four` (the classes `[0, 4, c]` of
discriminant `16` carry `χ₋₄(c)`), `integral_gauss_four_pi` (`∫ e^{−4πvt²} dt = 1/(2√v)`). By
hand, the `e(τ)`-coefficient of `(Φ*f)₀` is `b e^{−2πv}`, `b = 2⁹·8!/π⁹·L(f ⊗ χ₋₄, 9)`
(`= 2S`, `S` the series of round 10); `scripts/numerics/shk_adjoint_constant.py` checks that this
`b` with `c(4) = −2` and stage (c) give Kohnen–Zagier's constant to `1 + 10^{−14}`.

**Item 4.** `exists_hMu_eq_smul_hTen` (`S⁺_{19/2} = ℂh` componentwise, from
`finrank_jacobiCuspCoeffs_ten`), `shkLift_hTen_eq` (`Φh = −4096 ΔE₆`), and
**`kohnenZagierMinusFour_of_adjoint`**: `KohnenZagierMinusFour` follows from two hypotheses of
this one theorem, (H) `Φ*(ΔE₆)` is the component pair of some `G ∈ S⁺_{19/2}`, and (D)
`c_G(4) = b`. Both are true (Kohnen–Zagier, §II), neither contains the conclusion, and neither
has a witness yet: they are exactly what is open. No named inputs. No novelty is claimed.

## Construction sheet: what is missing

(d1) **The `u`-integral.** `∫₀¹ (Φ*f)₀(u + iv) e(−u) du = √v e^{−2πv} ∫_{𝒟} Σ_{Δ(Q) = 16} W(Q)
  Q(z, 1)^λ e^{−πvQ_z²/4} f dμ`: Fubini on `[0, 1] × 𝒟` with the majorant of
  `norm_twKer_le_kerC`, and orthogonality (as in `LiftFourier.integral_Ico_qser_mul`).
(d2) **The orbits.** `{Δ(Q) = 16} = ⊔_{c mod 4} [0, 4, c]∘PSL₂(ℤ)`, freely (a primitive root
  `(p, q)` of `Q` completes to `γ ∈ SL₂(ℤ)` with `Q∘γ = [0, ±4, c]`); then
  `IsFundamentalDomain.integral_eq_tsum''` or `LiftUnfold.integral_strip_eq_fdo_tsum`.
(d3) **The `ℍ`-integral.** `z ↦ z − c/4` and `Σ_c χ(c) e(−nc/4) = −2iχ₋₄(n)` give `−2i f_χ`;
  `x = ty`, `integral_gauss_four_pi`, and the Mellin transform along the ray `y(t + i)`,
  `i^λ (λ − 1)! (2π)^{−λ} L(f_χ, λ) (t + i)^{−λ}`. The last is a rotation of the Mellin contour:
  it needs the decay of `f_χ` at the cusp `0` inside sectors (the Fricke law of
  `S75.TwistFricke`, as in round 10) and holomorphy in the direction of the ray. At the centre
  `Σ χ(n)a_n n^{−λ}` does not converge absolutely, so termwise integration is not available.
(H) **Holomorphy of `Φ*f`.** One of: the Shintani–Niwa differential equation (the `τ`-lowering of
  the kernel is a `z`-derivative, then Stokes on `𝒟`); the full Fourier expansion of `Φ*f`
  (`Δ < 0` vanishing by the mean-value property, `Δ = 0` by cuspidality, `Δ > 0` non-square as
  cycle integrals); or a Poincaré series `P₄ ∈ S⁺_{19/2}` with its unfolding, which gives
  `β = ⟨P₄, Φ*f⟩/⟨P₄, h⟩` without (H). Absence check (8 Dec 2026): `grep -rli poincare` over
  `TauTrack` finds only Poincaré duality (`Haberland/Polarization`, S47, S48, S51, S52, S62,
  S75); `ls` of TauCeti `NumberTheory/ModularForms` (60 entries) has no Poincaré series, and its
  `ThetaLift/` is the lift-chain bookkeeping of the GRH formalisation, not a Shintani lift;
  morley-smith-formal `origin/main` matches only `CyclesOnTori`.

**Links reached.** The corpus's kernel majorant (`KernelConvergence.majK`,
`TwistPoisson.norm_twKer_le`), made uniform on `𝒟`, carries Fubini for the pair `Φ`, `Φ*`: the
adjointness of the Shintani–Kohnen lift for the twisted kernel at `D = −4`. With round 10
(`S⁺_{19/2} = ℂh`, `Φh = −4096 ΔE₆`, the norms, `L(ΔE₆ ⊗ χ₋₄, 9) > 0` from
`CentralNonvanishing`), Kohnen–Zagier at `D = −4` is reduced to one Fourier coefficient and
holomorphy, with the constant checked.

Sources: Kohnen–Zagier, *Invent. Math.* 64 (1981), §II; Shintani, *Nagoya Math. J.* 58 (1975);
Niwa, *Nagoya Math. J.* 56 (1975); Kohnen, *Math. Ann.* 271 (1985); Zagier, *Modular forms
associated to real quadratic fields*, *Invent. Math.* 30 (1975) (unfolding over forms of
square discriminant) `[memory]`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## The Gaussian sum over `ℤ³` and the majorant constant on `𝒟` -/

section Gauss

/-- `Σ_{(a, b, c) ∈ ℤ³} e^{−δ(a² + b² + c²)} = (Σ_{n ∈ ℤ} e^{−δn²})³`. -/
theorem tsum_gauss3_eq {δ : ℝ} (hδ : 0 < δ) :
    ∑' Q : BQF, Real.exp (-δ * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)) =
      (∑' n : ℤ, Real.exp (-δ * (n : ℝ) ^ 2)) ^ 3 := by
  set g : ℤ → ℝ := fun n ↦ Real.exp (-δ * (n : ℝ) ^ 2) with hg
  have hs : Summable g := by
    refine (summable_exp_sq_int (v := δ / π) (by positivity)).congr fun n ↦ ?_
    simp only [hg]
    congr 1
    field_simp
  have hsn : Summable fun n ↦ ‖g n‖ := summable_norm_iff.mpr hs
  have h2 : (∑' n, g n) * (∑' n, g n) = ∑' p : ℤ × ℤ, g p.1 * g p.2 :=
    tsum_mul_tsum_of_summable_norm hsn hsn
  have hs2 : Summable fun p : ℤ × ℤ ↦ ‖g p.1 * g p.2‖ :=
    summable_norm_iff.mpr (summable_mul_of_summable_norm hsn hsn)
  have h3 : (∑' n, g n) * (∑' p : ℤ × ℤ, g p.1 * g p.2) =
      ∑' t : ℤ × ℤ × ℤ, g t.1 * (g t.2.1 * g t.2.2) :=
    tsum_mul_tsum_of_summable_norm (g := fun p : ℤ × ℤ ↦ g p.1 * g p.2) hsn hs2
  have he := (TauCeti.BinaryQuadraticForm.equivProd (R := ℤ)).tsum_eq
    (fun t : ℤ × ℤ × ℤ ↦ g t.1 * (g t.2.1 * g t.2.2))
  rw [show (∑' n, g n) ^ 3 = (∑' n, g n) * ((∑' n, g n) * (∑' n, g n)) by ring, h2, h3, ← he]
  refine tsum_congr fun Q ↦ ?_
  simp only [hg, TauCeti.BinaryQuadraticForm.equivProd_apply, ← Real.exp_add]
  congr 1
  ring

/-- `Σ_{ℤ³} e^{−δ(a² + b² + c²)} ≤ (3 + 2/δ)³` (`LiftDominate.tsum_exp_sq_int_le`). -/
theorem tsum_gauss3_le {δ : ℝ} (hδ : 0 < δ) :
    ∑' Q : BQF, Real.exp (-δ * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)) ≤
      (3 + 2 / δ) ^ 3 := by
  rw [tsum_gauss3_eq hδ]
  have h := tsum_exp_sq_int_le (v := δ / π) (by positivity)
  have he : ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * (δ / π))) =
      ∑' n : ℤ, Real.exp (-δ * (n : ℝ) ^ 2) := by
    refine tsum_congr fun n ↦ ?_
    congr 1
    field_simp
  rw [he, show π * (δ / π) = δ by field_simp] at h
  have h0 : 0 ≤ ∑' n : ℤ, Real.exp (-δ * (n : ℝ) ^ 2) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  exact pow_le_pow_left₀ h0 h 3

/-- **The majorant constant on the strip** `|x| ≤ ½`, `y ≥ ½`: `K(z) ≤ 14 + 5y²`. -/
theorem majK_le {z : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) :
    majK z ≤ 14 + 5 * z.im ^ 2 := by
  have hy0 := z.im_pos
  have hX : z.re ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg z.re, sq_abs z.re]
  have hY : 1 / 4 ≤ z.im ^ 2 := by nlinarith
  have hY0 : 0 < z.im ^ 2 := by positivity
  have hX0 : 0 ≤ z.re ^ 2 := sq_nonneg _
  have e : majK z = 1 / (2 * z.im ^ 2) + 2 + 4 * (z.re ^ 2 / z.im ^ 2) +
      3 * (z.im ^ 2 + z.re ^ 2 * (z.re ^ 2 / z.im ^ 2) / 2 + z.re ^ 2 + z.im ^ 2 / 2 +
        2 * z.re ^ 2 + 4 * z.re ^ 2 * (z.re ^ 2 / z.im ^ 2)) := by
    unfold majK
    field_simp
    ring
  have h1 : 1 / (2 * z.im ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : z.re ^ 2 / z.im ^ 2 ≤ 1 := by
    rw [div_le_one hY0]
    linarith
  have h2' : 0 ≤ z.re ^ 2 / z.im ^ 2 := div_nonneg hX0 hY0.le
  have h3 : z.re ^ 2 * (z.re ^ 2 / z.im ^ 2) ≤ 1 / 4 * 1 :=
    mul_le_mul hX h2 h2' (by norm_num)
  rw [e]
  nlinarith

/-- The kernel constant: `‖K_μ(τ, z)‖ ≤ kerC λ (Im z)` on `Im τ ≥ ½`, `|Re z| ≤ ½`, `Im z ≥ ½`. -/
noncomputable def kerC (lam : ℕ) (y : ℝ) : ℝ :=
  lam.factorial * (Real.exp (32 / π) * (3 + 64 * (14 + 5 * y ^ 2) / π) ^ 3)

theorem norm_twKer_le_kerC (lam : ℕ) (μ : ℤ) {τ : ℂ} {z : ℍ} (hτ : 1 / 2 ≤ τ.im)
    (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) : ‖twKer lam μ τ z‖ ≤ kerC lam z.im := by
  set M := 14 + 5 * z.im ^ 2 with hMdef
  have hM : 0 < M := by positivity
  have hτ4 : 1 / 8 ≤ (τ / 4).im := by rw [Complex.div_ofNat_im]; linarith
  have h := norm_twKer_le (v₀ := 1 / 8) (y₀ := 1 / 2) (M := M) (τ := τ) (z := z) (by norm_num)
    (by norm_num) hM hτ4 hy (majK_le hx hy) lam μ
  refine h.trans ?_
  unfold kerC
  have hδ : 0 < π * (1 / 8) / (4 * M) := by positivity
  have hg := tsum_gauss3_le hδ
  have e1 : 1 / (π * (1 / 8) * (1 / 2) ^ 2) = 32 / π := by field_simp; norm_num
  have e2 : 2 / (π * (1 / 8) / (4 * M)) = 64 * M / π := by field_simp; ring
  rw [e1]
  rw [e2] at hg
  gcongr

theorem kerC_le (lam : ℕ) {y : ℝ} (hy : 1 / 2 ≤ y) :
    kerC lam y ≤ lam.factorial * Real.exp (32 / π) * 1400 ^ 3 * y ^ 6 := by
  have hpi := Real.pi_gt_three
  have hy2 : 1 / 4 ≤ y ^ 2 := by nlinarith
  have hb : 3 + 64 * (14 + 5 * y ^ 2) / π ≤ 1400 * y ^ 2 := by
    have h1 : 64 * (14 + 5 * y ^ 2) / π ≤ 64 * (14 + 5 * y ^ 2) / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    nlinarith
  have h0 : 0 ≤ 3 + 64 * (14 + 5 * y ^ 2) / π := by positivity
  have hc := pow_le_pow_left₀ h0 hb 3
  unfold kerC
  rw [show lam.factorial * Real.exp (32 / π) * 1400 ^ 3 * y ^ 6 =
    lam.factorial * (Real.exp (32 / π) * (1400 * y ^ 2) ^ 3) by ring]
  gcongr

end Gauss

/-! ## Exponential decay of level-one cusp forms on `Im z ≥ ½` -/

section Decay

/-- **`|f(z)| ≤ C e^{−2πy}` on `Im z ≥ ½`** for a level-one cusp form of weight `k ≥ 0`: Mathlib's
`CuspFormClass.exp_decay_atImInfty` near `i∞`, and `CuspFormClass.exists_bound`
(`|f| ≤ B y^{−k/2}`) below. -/
theorem exists_norm_cuspForm_le_exp {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-(2 * π * z.im)) := by
  obtain ⟨c, hc, hO⟩ :=
    (CuspFormClass.exp_decay_atImInfty f one_pos one_mem_strictPeriods_SL).exists_pos
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hO.bound
  obtain ⟨B, hB⟩ := CuspFormClass.exists_bound f
  set D := |B| / (1 / 2 : ℝ) ^ ((k : ℝ) / 2)
  have hD : 0 ≤ D := by positivity
  refine ⟨c + D * Real.exp (2 * π * A), by positivity, fun z hz ↦ ?_⟩
  have hE := Real.exp_pos (-(2 * π * z.im))
  by_cases hzA : A ≤ z.im
  · have h := hA z hzA
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
    rw [show -2 * π * z.im / 1 = -(2 * π * z.im) by ring] at h
    have : 0 ≤ D * Real.exp (2 * π * A) * Real.exp (-(2 * π * z.im)) := by positivity
    nlinarith
  · push Not at hzA
    have hk2 : (0 : ℝ) ≤ (k : ℝ) / 2 := by
      have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hp : (1 / 2 : ℝ) ^ ((k : ℝ) / 2) ≤ z.im ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hz hk2
    have hp0 : 0 < (1 / 2 : ℝ) ^ ((k : ℝ) / 2) := by positivity
    have h1 : ‖f z‖ ≤ D := by
      refine (hB z).trans ?_
      calc B / z.im ^ ((k : ℝ) / 2) ≤ |B| / z.im ^ ((k : ℝ) / 2) := by
            gcongr; exact le_abs_self B
        _ ≤ D := div_le_div_of_nonneg_left (abs_nonneg B) hp0 hp
    have h2 : 1 ≤ Real.exp (2 * π * A) * Real.exp (-(2 * π * z.im)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    have : 0 ≤ c * Real.exp (-(2 * π * z.im)) := by positivity
    nlinarith

end Decay

/-! ## Joint continuity of the kernel in `(τ, z)` -/

section Joint

theorem continuous_kerTerm (lam : ℕ) (μ : ℤ) (Q : BQF) :
    Continuous fun p : ℍ × ℍ ↦ (wM4 μ Q.a Q.b Q.c : ℂ) *
      (qz p.2.re p.2.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp ((p.1 : ℂ) / 4).re ((p.1 : ℂ) / 4).im p.2.re p.2.im 0 Q.a Q.b Q.c)) := by
  have hy : ∀ p : ℍ × ℍ, ((p.2.im : ℝ) : ℂ) ≠ 0 := fun p ↦ by exact_mod_cast p.2.im_pos.ne'
  have cx : Continuous fun p : ℍ × ℍ ↦ ((p.2.re : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_re.comp continuous_snd)
  have cy : Continuous fun p : ℍ × ℍ ↦ ((p.2.im : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp continuous_snd)
  have c4 : Continuous fun p : ℍ × ℍ ↦ (p.1 : ℂ) / 4 :=
    (UpperHalfPlane.continuous_coe.comp continuous_fst).div_const 4
  have cu : Continuous fun p : ℍ × ℍ ↦ ((((p.1 : ℂ) / 4).re : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp c4)
  have cv : Continuous fun p : ℍ × ℍ ↦ ((((p.1 : ℂ) / 4).im : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp c4)
  have cz : Continuous fun p : ℍ × ℍ ↦ ((p.2.re : ℝ) : ℂ) + ((p.2.im : ℝ) : ℂ) * I :=
    cx.add (cy.mul continuous_const)
  have hq : Continuous fun p : ℍ × ℍ ↦ qz p.2.re p.2.im Q.a Q.b Q.c := by
    have hnum : Continuous fun p : ℍ × ℍ ↦ (Q.a : ℂ) * (((p.2.re : ℝ) : ℂ) +
        ((p.2.im : ℝ) : ℂ) * I) ^ 2 + (Q.b : ℂ) * (((p.2.re : ℝ) : ℂ) + ((p.2.im : ℝ) : ℂ) * I) +
        (Q.c : ℂ) :=
      ((continuous_const.mul (cz.pow 2)).add (continuous_const.mul cz)).add continuous_const
    exact hnum.div (cy.pow 2) fun p ↦ pow_ne_zero 2 (hy p)
  have hr : Continuous fun p : ℍ × ℍ ↦ ((Q.a : ℂ) * (((p.2.re : ℝ) : ℂ) ^ 2 +
      ((p.2.im : ℝ) : ℂ) ^ 2) + (Q.b : ℂ) * ((p.2.re : ℝ) : ℂ) + (Q.c : ℂ)) /
      ((p.2.im : ℝ) : ℂ) :=
    (((continuous_const.mul ((cx.pow 2).add (cy.pow 2))).add (continuous_const.mul cx)).add
      continuous_const).div cy hy
  have hs : Continuous fun p : ℍ × ℍ ↦
      sgExp ((p.1 : ℂ) / 4).re ((p.1 : ℂ) / 4).im p.2.re p.2.im 0 Q.a Q.b Q.c := by
    have e : (fun p : ℍ × ℍ ↦
        sgExp ((p.1 : ℂ) / 4).re ((p.1 : ℂ) / 4).im p.2.re p.2.im 0 Q.a Q.b Q.c) =
        fun p ↦ 0 * qz p.2.re p.2.im Q.a Q.b Q.c +
          π * I * ((((p.1 : ℂ) / 4).re : ℝ) : ℂ) * ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / 2 -
          π * ((((p.1 : ℂ) / 4).im : ℝ) : ℂ) * (((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) +
            2 * (((Q.a : ℂ) * (((p.2.re : ℝ) : ℂ) ^ 2 + ((p.2.im : ℝ) : ℂ) ^ 2) +
              (Q.b : ℂ) * ((p.2.re : ℝ) : ℂ) + (Q.c : ℂ)) / ((p.2.im : ℝ) : ℂ)) ^ 2) / 2 := by
      funext p
      unfold sgExp qz
      ring
    rw [e]
    exact ((continuous_const.mul hq).add ((((continuous_const.mul cu).mul
      continuous_const)).div_const 2)).sub (((continuous_const.mul cv).mul
      (continuous_const.add (continuous_const.mul (hr.pow 2)))).div_const 2)
  exact continuous_const.mul ((hq.pow lam).mul hs.cexp)

/-- **`(τ, z) ↦ K_μ^{(λ)}(τ, z)` is jointly continuous on `ℍ × ℍ`**: the series `twKer_eq_tsum`
converges uniformly on `{Im τ > 4v₀, Im z > y₀, K(z) < M}` (majorant `norm_qz_pow_mul_le`). -/
theorem continuous_twKer_prod (lam : ℕ) (μ : ℤ) :
    Continuous fun p : ℍ × ℍ ↦ twKer lam μ p.1 p.2 := by
  have heq : (fun p : ℍ × ℍ ↦ twKer lam μ p.1 p.2) = fun p : ℍ × ℍ ↦
      ∑' Q : BQF, (wM4 μ Q.a Q.b Q.c : ℂ) * (qz p.2.re p.2.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp ((p.1 : ℂ) / 4).re ((p.1 : ℂ) / 4).im p.2.re p.2.im 0 Q.a Q.b Q.c)) :=
    funext fun p ↦ twKer_eq_tsum p.1.im_pos p.2 lam μ
  rw [heq, continuous_iff_continuousAt]
  intro p₀
  have c4 : Continuous fun p : ℍ × ℍ ↦ (p.1 : ℂ) / 4 :=
    (UpperHalfPlane.continuous_coe.comp continuous_fst).div_const 4
  have cK : Continuous fun p : ℍ × ℍ ↦ majK p.2 := by
    have hy : ∀ p : ℍ × ℍ, 2 * p.2.im ^ 2 ≠ 0 := fun p ↦ by have := p.2.im_pos; positivity
    have cx : Continuous fun p : ℍ × ℍ ↦ p.2.re :=
      UpperHalfPlane.continuous_re.comp continuous_snd
    have cy : Continuous fun p : ℍ × ℍ ↦ p.2.im :=
      UpperHalfPlane.continuous_im.comp continuous_snd
    have ci : Continuous fun p : ℍ × ℍ ↦ 1 / (2 * p.2.im ^ 2) :=
      continuous_const.div (continuous_const.mul (cy.pow 2)) hy
    have c2 : Continuous fun p : ℍ × ℍ ↦ 2 + 8 * p.2.re ^ 2 * (1 / (2 * p.2.im ^ 2)) :=
      continuous_const.add ((continuous_const.mul (cx.pow 2)).mul ci)
    exact (ci.add c2).add (continuous_const.mul (((cy.pow 2).add
      ((((cx.pow 2).add (cy.pow 2)).pow 2).mul ci)).add ((cx.pow 2).mul c2)))
  set v₀ := ((p₀.1 : ℂ) / 4).im / 2 with hv₀def
  set y₀ := p₀.2.im / 2 with hy₀def
  set M := majK p₀.2 + 1 with hMdef
  have hpos : 0 < ((p₀.1 : ℂ) / 4).im := by
    rw [Complex.div_ofNat_im]; exact div_pos p₀.1.im_pos four_pos
  have hv₀ : 0 < v₀ := by rw [hv₀def]; positivity
  have hy₀ : 0 < y₀ := by rw [hy₀def]; exact half_pos p₀.2.im_pos
  have hM : 0 < M := by have := majK_pos p₀.2; rw [hMdef]; linarith
  set U : Set (ℍ × ℍ) := {p | v₀ < ((p.1 : ℂ) / 4).im ∧ y₀ < p.2.im ∧ majK p.2 < M}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp c4)).inter
      ((isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp continuous_snd)).inter
        (isOpen_lt cK continuous_const))
  have hp₀ : p₀ ∈ U := by
    refine ⟨by rw [hv₀def]; linarith, by rw [hy₀def]; linarith [p₀.2.im_pos],
      by rw [hMdef]; linarith⟩
  have hδ : 0 < π * v₀ / (4 * M) := by positivity
  refine (continuousOn_tsum (u := fun Q : BQF ↦ (lam.factorial : ℝ) *
      (Real.exp ((0 + 1) ^ 2 / (π * v₀ * y₀ ^ 2)) *
        Real.exp (-(π * v₀ / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))))
    (fun Q ↦ (continuous_kerTerm lam μ Q).continuousOn)
    (((summable_gauss3 hδ).mul_left _).mul_left _) ?_).continuousAt (hU.mem_nhds hp₀)
  intro Q p hp
  rw [norm_mul]
  have hW : ‖(wM4 μ Q.a Q.b Q.c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast abs_wM4_le μ Q.a Q.b Q.c
  have hb := norm_qz_pow_mul_le (τ := (p.1 : ℂ) / 4) (z := p.2) (w := 0) (S := 0) hv₀ hy₀
    ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2, by simp⟩ lam Q
  exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

theorem continuous_twKerV_prod (lam : ℕ) (μ : ℤ) :
    Continuous fun p : ℍ × ℍ ↦ twKerV lam μ p.1 p.2 :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp continuous_fst)))).mul
    (continuous_twKer_prod lam μ)

end Joint

/-! ## Stage (c): the adjoint of the lift and Fubini on `𝒟ᵒ × 𝒟ᵒ` -/

section Adjoint

theorem mem_fdo_bounds {z : ℍ} (hz : z ∈ ModularGroup.fdo) : |z.re| ≤ 1 / 2 ∧ 1 / 2 ≤ z.im := by
  have h3 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
  have hy := z.im_pos
  exact ⟨hz.2.le, by nlinarith⟩

theorem continuous_cuspForm {k : ℤ} (f : CuspForm 𝒮ℒ k) : Continuous fun z : ℍ ↦ f z :=
  (ModularFormClass.holo f).continuous

theorem integrable_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : Integrable (fun x ↦ conj (f x)) μ :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by rw [Complex.norm_conj])

theorem volume_fdo_ne_top : volume ModularGroup.fdo ≠ ⊤ := by
  have hsub : ModularGroup.fdo ⊆ ModularGroup.fd := fun τ h ↦ by
    rw [ModularGroup.fdo_eq_interior_fd] at h; exact interior_subset h
  exact ((measure_mono hsub).trans_lt ModularGroup.volume_fd_lt_top).ne

/-- **The `z`-side bound**: `K(y) |f(z)| y^{2λ} ≤ λ! e^{32/π} 1400³ C (2λ + 6)!/(2π)^{2λ+6}` on
`Im z ≥ ½`, from `kerC_le` and `|f| ≤ C e^{−2πy}`. -/
theorem kerC_mul_norm_le {k : ℤ} (f : CuspForm 𝒮ℒ k) (lam : ℕ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-(2 * π * z.im))) {z : ℍ}
    (hy : 1 / 2 ≤ z.im) :
    kerC lam z.im * ‖f z‖ * z.im ^ (2 * lam) ≤ lam.factorial * Real.exp (32 / π) * 1400 ^ 3 *
      C * ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6)) := by
  have hy0 := z.im_pos
  have hK := kerC_le lam hy
  have hf := hC z hy
  have hK0 : 0 ≤ kerC lam z.im := by unfold kerC; positivity
  have hE := pow_mul_exp_neg_le (2 * lam + 6) (ε := 2 * π) (x := z.im) (by positivity) hy0.le
  set K₀ := (lam.factorial : ℝ) * Real.exp (32 / π) * 1400 ^ 3
  have hK₀ : 0 ≤ K₀ := by positivity
  calc kerC lam z.im * ‖f z‖ * z.im ^ (2 * lam)
      ≤ (K₀ * z.im ^ 6) * (C * Real.exp (-(2 * π * z.im))) * z.im ^ (2 * lam) := by
        gcongr
    _ = K₀ * C * (z.im ^ (2 * lam + 6) * Real.exp (-(2 * π * z.im))) := by ring
    _ ≤ K₀ * C * ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6)) := by gcongr

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

/-- **The lift density, uniformly**: on `Im τ ≥ ½`, `|Re z| ≤ ½`, `Im z ≥ ½`,
`|F_z(τ)| ≤ 2C K(y) (λ + 1)! (2/π)^{λ+1}` (the proof of `exists_bound_liftDensity`, with the
kernel constant explicit in `z`). -/
theorem norm_liftDensity_le_kerC {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ τ : ℂ, 1 / 2 ≤ τ.im → ‖H.hMu0 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) ∧
      ‖H.hMu1 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)))
    {z τ : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (hτ : 1 / 2 ≤ τ.im) :
    ‖liftDensity H z τ‖ ≤
      2 * C * kerC lam z.im * ((lam + 1).factorial * (2 / π) ^ (lam + 1)) := by
  have hv := τ.im_pos
  have hv' : 1 / 2 ≤ (τ : ℂ).im := hτ
  obtain ⟨e0, e1⟩ := hC τ hv'
  replace e0 : ‖H.hMu0 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) := e0
  replace e1 : ‖H.hMu1 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) := e1
  set L := kerC lam z.im
  have hK : ∀ μ : ℤ, ‖twKer lam μ τ z‖ ≤ L := fun μ ↦ norm_twKer_le_kerC lam μ hv' hx hy
  have hL : 0 ≤ L := (norm_nonneg _).trans (hK 0)
  have hV : ∀ μ : ℤ, ‖twKerV lam μ τ z‖ ≤ Real.sqrt τ.im * L := fun μ ↦ by
    unfold twKerV
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK μ) (Real.sqrt_nonneg _)
  have hpow : Real.sqrt τ.im * τ.im ^ ((lam : ℝ) + 1 / 2) = τ.im ^ (lam + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv, show (1 / 2 : ℝ) + ((lam : ℝ) + 1 / 2) =
      ((lam + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hR : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  have hE := Real.exp_pos (-(π * τ.im / 2))
  have hfin := pow_mul_exp_le (lam + 1) hv.le
  unfold liftDensity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  have hsum : ‖H.hMu0 τ * conj (twKerV lam 0 τ z) + H.hMu1 τ * conj (twKerV lam 1 τ z)‖ ≤
      2 * (C * Real.exp (-(π * τ.im / 2))) * (Real.sqrt τ.im * L) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have a0 := mul_le_mul e0 (hV 0) (norm_nonneg _) (by positivity)
    have a1 := mul_le_mul e1 (hV 1) (norm_nonneg _) (by positivity)
    linarith
  calc ‖H.hMu0 τ * conj (twKerV lam 0 τ z) + H.hMu1 τ * conj (twKerV lam 1 τ z)‖ *
        τ.im ^ ((lam : ℝ) + 1 / 2)
      ≤ 2 * (C * Real.exp (-(π * τ.im / 2))) * (Real.sqrt τ.im * L) *
          τ.im ^ ((lam : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_right hsum hR
    _ = 2 * C * L * (τ.im ^ (lam + 1) * Real.exp (-(π * τ.im / 2))) := by
        rw [← hpow]; ring
    _ ≤ 2 * C * L * ((lam + 1).factorial * (2 / π) ^ (lam + 1)) := by
        gcongr

theorem continuous_liftDensity_prod : Continuous fun p : ℍ × ℍ ↦ liftDensity H p.1 p.2 := by
  have k0 : Continuous fun p : ℍ × ℍ ↦ twKerV lam 0 p.2 p.1 := by
    have := (continuous_twKerV_prod lam 0).comp
      ((continuous_snd (X := ℍ) (Y := ℍ)).prodMk continuous_fst)
    exact this
  have k1 : Continuous fun p : ℍ × ℍ ↦ twKerV lam 1 p.2 p.1 := by
    have := (continuous_twKerV_prod lam 1).comp
      ((continuous_snd (X := ℍ) (Y := ℍ)).prodMk continuous_fst)
    exact this
  unfold liftDensity
  exact ((((continuous_hMu0 H).comp continuous_snd).mul (Complex.continuous_conj.comp k0)).add
    (((continuous_hMu1 H).comp continuous_snd).mul (Complex.continuous_conj.comp k1))).mul
    (Complex.continuous_ofReal.comp ((UpperHalfPlane.continuous_im.comp continuous_snd).rpow_const
      fun p ↦ .inl p.2.im_ne_zero))

/-- **The adjoint of the lift**, component `μ`:
`(Φ*f)_μ(τ) = ∫_{𝒟ᵒ} √v K_μ(τ, z) f(z) y^{2λ} dμ(z)`. -/
noncomputable def adjMu (lam : ℕ) (μ : ℤ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ∫ z in ModularGroup.fdo, twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)

/-- The integrand of `(Φ*f)_μ(τ)` is integrable over `𝒟ᵒ` for `Im τ ≥ ½`. -/
theorem integrableOn_adjMu {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) (μ : ℤ) {τ : ℍ}
    (hτ : 1 / 2 ≤ τ.im) :
    IntegrableOn (fun z ↦ twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))
      ModularGroup.fdo volume := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cuspForm_le_exp hk f
  have hcont : Continuous fun z : ℍ ↦ twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
    (((continuous_twKerV_prod lam μ).comp (continuous_const.prodMk continuous_id)).mul
      (continuous_cuspForm f)).mul
      (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _))
  refine Measure.integrableOn_of_bounded (M := Real.sqrt τ.im * ((lam.factorial : ℝ) *
      Real.exp (32 / π) * 1400 ^ 3 * C * ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))))
    volume_fdo_ne_top hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
    (Filter.Eventually.of_forall fun z hz ↦ ?_)
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hτ' : 1 / 2 ≤ (τ : ℂ).im := hτ
  have hK := norm_twKer_le_kerC lam μ hτ' hx hy
  have hb := kerC_mul_norm_le f lam hC0 hC hy
  have hy0 := z.im_pos
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold twKerV
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs := Real.sqrt_nonneg τ.im
  calc Real.sqrt τ.im * ‖twKer lam μ (↑τ) z‖ * ‖f z‖ * z.im ^ (2 * lam)
      ≤ Real.sqrt τ.im * kerC lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
    _ = Real.sqrt τ.im * (kerC lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
    _ ≤ _ := by gcongr

/-- **Stage (c), the adjointness of the lift**: for `h ∈ S⁺_{λ+½}` and `f ∈ S_k(SL₂(ℤ))`
(`k ≥ 0`), with `w(z) = y^{2λ}`,

`∫_{𝒟ᵒ} Φh(z) \overline{f(z)} y^{2λ} dμ(z) =
  ∫_{𝒟ᵒ} Σ_μ h_μ(τ) \overline{(Φ*f)_μ(τ)} v^{λ+½} dμ(τ)`,

i.e. `⟨Φh, f⟩ = 4^{λ+½} ⟨h, Φ*f⟩` in the normalisations of `petOne` and `plusPet`. Fubini on
`𝒟ᵒ × 𝒟ᵒ`: the integrand is jointly continuous (`continuous_twKer_prod`) and bounded
(`norm_liftDensity_le_kerC`: the kernel grows like `y⁶`; `exists_norm_cuspForm_le_exp`:
`f` decays like `e^{−2πy}`), and `vol(𝒟) < ∞`. -/
theorem lift_adjoint {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) :
    ∫ z in ModularGroup.fdo, shkLift H z * (conj (f z) * ((z.im ^ (2 * lam) : ℝ) : ℂ)) =
      ∫ τ in ModularGroup.fdo, (H.hMu0 τ * conj (adjMu lam 0 f τ) +
        H.hMu1 τ * conj (adjMu lam 1 f τ)) * ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  have hmeas := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  obtain ⟨C, hC0, hC⟩ := exists_norm_hMu_le_exp H (v₀ := 1 / 2) (by norm_num)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk f
  -- the joint integrand
  set F : ℍ → ℍ → ℂ := fun z τ ↦
    liftDensity H z τ * (conj (f z) * ((z.im ^ (2 * lam) : ℝ) : ℂ)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hw' : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
    exact (continuous_liftDensity_prod H).mul ((Complex.continuous_conj.comp
      ((continuous_cuspForm f).comp continuous_fst)).mul (hw'.comp continuous_fst))
  set B := 2 * C * ((lam + 1).factorial * (2 / π) ^ (lam + 1)) * ((lam.factorial : ℝ) *
    Real.exp (32 / π) * 1400 ^ 3 * Cf * ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6)))
  have hFb : ∀ z ∈ ModularGroup.fdo, ∀ τ ∈ ModularGroup.fdo, ‖F z τ‖ ≤ B := by
    intro z hz τ hτ
    obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
    have hτ2 := (mem_fdo_bounds hτ).2
    have h1 := norm_liftDensity_le_kerC H hC0 hC hx hy hτ2
    have h2 := kerC_mul_norm_le f lam hCf0 hCf hy
    have hy0 := z.im_pos
    simp only [hF]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    set P := (2 * C * ((lam + 1).factorial * (2 / π) ^ (lam + 1)))
    have hP : 0 ≤ P := by positivity
    calc ‖liftDensity H z τ‖ * (‖f z‖ * z.im ^ (2 * lam))
        ≤ (P * kerC lam z.im) * (‖f z‖ * z.im ^ (2 * lam)) := by
          gcongr
          calc ‖liftDensity H z τ‖ ≤ _ := h1
            _ = P * kerC lam z.im := by ring
      _ = P * (kerC lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left h2 hP
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict ModularGroup.fdo).prod (volume.restrict ModularGroup.fdo)) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable B ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hmeas.prod hmeas)] with p hp
    exact hFb p.1 hp.1 p.2 hp.2
  -- unfold `Φh` and swap
  have hL : ∀ z, shkLift H z * (conj (f z) * ((z.im ^ (2 * lam) : ℝ) : ℂ)) =
      ∫ τ in ModularGroup.fdo, F z τ :=
    fun z ↦ (integral_mul_const _ _).symm
  simp only [hL]
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun hmeas fun τ hτ ↦ ?_
  have hτ2 := (mem_fdo_bounds hτ).2
  set R : ℂ := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  set g : ℤ → ℍ → ℂ := fun μ z ↦ twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) with hg
  have e : ∀ z, F z τ = R * (H.hMu0 τ * conj (g 0 z)) + R * (H.hMu1 τ * conj (g 1 z)) := by
    intro z
    simp only [hF, hg, liftDensity, map_mul, Complex.conj_ofReal, R]
    ring
  have i0 : Integrable (fun z ↦ R * (H.hMu0 τ * conj (g 0 z)))
      (volume.restrict ModularGroup.fdo) :=
    ((integrable_conj (integrableOn_adjMu hk f 0 hτ2)).const_mul _).const_mul _
  have i1 : Integrable (fun z ↦ R * (H.hMu1 τ * conj (g 1 z)))
      (volume.restrict ModularGroup.fdo) :=
    ((integrable_conj (integrableOn_adjMu hk f 1 hτ2)).const_mul _).const_mul _
  simp only [e]
  rw [integral_add i0 i1, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_conj, integral_conj]
  simp only [adjMu, hg]
  ring

end Adjoint

/-! ## Stage (d): seeds of the unfolding -/

section Seeds

/-- The `u`-integral of the `e(τ)`-coefficient keeps the forms of discriminant `16`; the four
`SL₂(ℤ)`-classes `[0, 4, c]` (`c mod 4`) have discriminant `16` … -/
theorem discrim_zero_four (c : ℤ) : (⟨0, 4, c⟩ : BQF).discrim = 16 := by
  rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  norm_num

/-- … and genus weight `W₀([0, 4, c]) = χ₋₄(c)`. -/
theorem wM4_zero_four (c : ℤ) : wM4 0 0 4 c = chiM4 c := by
  unfold wM4
  simp

/-- The Gaussian of the `t = x/y` integral: `∫ e^{−4πvt²} dt = 1/(2√v)`, which cancels the
`√v` of `√v K_μ`. -/
theorem integral_gauss_four_pi {v : ℝ} (hv : 0 < v) :
    ∫ t : ℝ, Real.exp (-(4 * π * v) * t ^ 2) = 1 / (2 * Real.sqrt v) := by
  rw [integral_gaussian]
  have hs := Real.sqrt_pos.mpr hv
  have h : π / (4 * π * v) = (1 / (2 * Real.sqrt v)) ^ 2 := by
    field_simp
    rw [Real.sq_sqrt hv.le]
    ring
  rw [h, Real.sqrt_sq (by positivity)]

end Seeds

/-! ## Item 4: Kohnen–Zagier at `D = −4` from (c), (d) and `dim S⁺_{19/2} = 1` -/

section KohnenZagier

theorem resPart_smul (a : ℂ) (b : ℤ → ℂ) (ρ N : ℤ) :
    resPart (a • b) ρ N = a * resPart b ρ N := by
  unfold resPart
  split_ifs <;> simp

theorem qser_smul (a : ℂ) (b : ℤ → ℂ) (x : ℂ) :
    qser (fun N ↦ a * b N) x = a * qser b x := by
  unfold qser
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- **`S⁺_{19/2}` is the line `ℂ·h`**: every plus form of weight `19/2` is `c·h` for the plus form
`h` of `φ_{10,1}` (`finrank_jacobiCuspCoeffs_ten`), componentwise. -/
theorem exists_hMu_eq_smul_hTen (G : PlusCuspForm (((9 : ℕ) : ℤ) + 1)) :
    ∃ c : ℂ, G.coeff 4 = c * hTen.coeff 4 ∧
      ∀ τ : ℂ, G.hMu0 τ = c * hTen.hMu0 τ ∧ G.hMu1 τ = c * hTen.hMu1 τ := by
  have hm : (2 : ℕ) ≤ 5 := by norm_num
  set v : jacobiCuspCoeffs (((9 : ℕ) : ℤ) + 1) :=
    ⟨hTen.coeff, coeff_mem_jacobiCuspCoeffs nine_hkm hm hTen⟩
  have hv : v ≠ 0 := fun h ↦ hTen_coeff_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp finrank_jacobiCuspCoeffs_ten
    ⟨G.coeff, coeff_mem_jacobiCuspCoeffs nine_hkm hm G⟩
  have hG : G.coeff = c • hTen.coeff := (congrArg Subtype.val hc).symm
  refine ⟨c, by rw [hG, Pi.smul_apply, smul_eq_mul], fun τ ↦ ⟨?_, ?_⟩⟩
  · show qser (resPart G.coeff 0) (τ / 4) = c * qser (resPart hTen.coeff 0) (τ / 4)
    rw [← qser_smul]
    congr 1
    funext N
    rw [hG, resPart_smul]
  · show qser (resPart G.coeff 3) (τ / 4) = c * qser (resPart hTen.coeff 3) (τ / 4)
    rw [← qser_smul]
    congr 1
    funext N
    rw [hG, resPart_smul]

/-- `Φh = −4096·ΔE₆` pointwise (`deltaE6`). -/
theorem shkLift_hTen_eq (z : ℍ) : shkLift hTen z = -4096 * deltaE6 z := by
  rw [← shkCusp_apply hTen even_nine_add_one z, deltaE6, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  field_simp

/-- **Item 4, reduced to the two outputs of stage (d)**: if the adjoint `Φ*(ΔE₆)` is the pair of
components of a plus cusp form `G ∈ S⁺_{19/2}` (holomorphy of the adjoint), and the coefficient
`c_G(4)` is `2⁹·8!/π⁹ · L(ΔE₆ ⊗ χ₋₄, 9)` (the value of the unfolding), then
**`KohnenZagierMinusFour`** holds. The proof: `S⁺_{19/2} = ℂh` gives `G = βh` with
`β = c_G(4)/c(4)`; stage (c) (`lift_adjoint`) with `Φh = −4096 ΔE₆` gives
`−4096⟨f, f⟩ = β̄·2^{19}⟨h, h⟩`; `β` is real (`L_deltaE6_chiNeg4_nine_pos`) and `c(4) = −2`.
`scripts/numerics/shk_adjoint_constant.py` checks the constant (`β = −S`, ratio `1 + 10^{−14}`). -/
theorem kohnenZagierMinusFour_of_adjoint (G : PlusCuspForm (((9 : ℕ) : ℤ) + 1))
    (hG0 : ∀ τ : ℍ, adjMu 9 0 deltaE6 τ = G.hMu0 τ)
    (hG1 : ∀ τ : ℍ, adjMu 9 1 deltaE6 τ = G.hMu1 τ)
    (hc : G.coeff 4 = 2 ^ 9 * (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 *
      ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9) :
    KohnenZagierMinusFour := by
  obtain ⟨c, hc4, hcomp⟩ := exists_hMu_eq_smul_hTen G
  have hadj := lift_adjoint (lam := 9) hTen (k := ((2 * 8 + 2 : ℕ) : ℤ)) (by norm_num) deltaE6
  set Lv := ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9 with hLv
  obtain ⟨hLre, hLim⟩ := L_deltaE6_chiNeg4_nine_pos
  have hLc : conj Lv = Lv := Complex.conj_eq_iff_im.mpr hLim
  -- the left side: `−4096 ⟨f, f⟩`
  have hl : ∀ z : ℍ, shkLift hTen z * (conj (deltaE6 z) * ((z.im ^ (2 * 9) : ℝ) : ℂ)) =
      -4096 * ((Complex.normSq (deltaE6 z) * z.im ^ (((2 * 8 + 2 : ℕ) : ℤ)) : ℝ) : ℂ) := by
    intro z
    have hz : z.im ^ (((2 * 8 + 2 : ℕ) : ℤ)) = z.im ^ (2 * 9) := by
      rw [zpow_natCast]
    rw [shkLift_hTen_eq, hz]
    push_cast
    rw [← Complex.mul_conj]
    ring
  -- the right side: `β̄ ∫ petNorm`
  have hr : ∀ τ : ℍ, (hTen.hMu0 τ * conj (adjMu 9 0 deltaE6 τ) +
      hTen.hMu1 τ * conj (adjMu 9 1 deltaE6 τ)) * ((τ.im ^ (((9 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) =
      conj c * ((petNorm hTen τ : ℝ) : ℂ) := by
    intro τ
    rw [hG0, hG1, (hcomp τ).1, (hcomp τ).2]
    unfold petNorm
    rw [show ((((9 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - 1 / 2 = ((9 : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
    have e0 : hTen.hMu0 τ * conj (hTen.hMu0 τ) = ((‖hTen.hMu0 τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e1 : hTen.hMu1 τ * conj (hTen.hMu1 τ) = ((‖hTen.hMu1 τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [map_mul]
    push_cast at e0 e1 ⊢
    linear_combination (conj c * ((τ.im ^ ((9 : ℝ) + 1 / 2) : ℝ) : ℂ)) * (e0 + e1)
  simp only [hl, hr] at hadj
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal] at hadj
  change -4096 * ((petOne deltaE6 : ℝ) : ℂ) =
    conj c * ((∫ τ in ModularGroup.fdo, petNorm hTen τ : ℝ) : ℂ) at hadj
  -- `∫ petNorm = 2^19 ⟨h, h⟩`
  have hpet : (∫ τ in ModularGroup.fdo, petNorm hTen τ) = 2 ^ 19 * plusPet hTen := by
    unfold plusPet
    have h4 : (4 : ℝ) ^ (-((((((9 : ℕ) : ℤ) + 1 : ℤ)) : ℝ) - 1 / 2)) * 2 ^ 19 = 1 := by
      rw [show -((((((9 : ℕ) : ℤ) + 1 : ℤ)) : ℝ) - 1 / 2) = -((19 : ℕ) : ℝ) / 2 by
        push_cast; ring, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * (-((19 : ℕ) : ℝ) / 2) = -((19 : ℕ) : ℝ) by ring, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    linear_combination (-(∫ τ in ModularGroup.fdo, petNorm hTen τ)) * h4
  rw [hpet] at hadj
  -- `c = −b/2`, real
  have hc' : c = -(2 ^ 9 * (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 * Lv) / 2 := by
    rw [← hc, hc4, hTen_coeff_four]
    ring
  have hcc : conj c = c := by
    rw [hc']
    simp only [map_neg, map_div₀, map_mul, map_pow, hLc, Complex.conj_ofReal, map_natCast,
      map_ofNat]
  rw [hcc, hc'] at hadj
  have hPh : ((plusPet hTen : ℝ) : ℂ) ≠ 0 := by exact_mod_cast plusPet_hTen_pos.ne'
  have hPf : ((petOne deltaE6 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast petOne_deltaE6_pos.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold KohnenZagierMinusFour
  rw [hTen_coeff_four]
  rw [div_eq_div_iff hPh hPf]
  push_cast at hadj ⊢
  field_simp at hadj ⊢
  norm_num [Nat.factorial] at hadj ⊢
  linear_combination (1 / 4096) * hadj

end KohnenZagier

end TauTrack.ShimuraKohnen
