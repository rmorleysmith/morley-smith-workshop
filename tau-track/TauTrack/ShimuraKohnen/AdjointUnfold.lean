module

public import TauTrack.ShimuraKohnen.AdjointFourier
public import TauCeti.NumberTheory.BinaryQuadraticForm.Split.Classes
import all TauCeti.Geometry.Hodge.Decomposition
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import all TauCeti.NumberTheory.BinaryQuadraticForm.Split.Classes
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauTrack.S54.Gauss32
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.Siegel.PlusSpaceLevelFour
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex

/-!
# Stage (d2) of Kohnen–Zagier at `D = −4`: the forms of discriminant `16` and the unfolding

Round 12, item 1 (d2).

**The classes.** `orbitDEquiv : PSL₂(ℤ) × Fin 4 ≃ {Q // Δ(Q) = 16}`,
`(g, c) ↦ g⁻¹·[0, 4, c]` (TauCeti's classification of split forms,
`BinaryQuadraticForm.Split.Classes`, with stabiliser `±1`): the classes of discriminant `16`
are `⊔_{c mod 4} [0, 4, c]∘PSL₂(ℤ)`, acting freely; `tsum_sixteen_eq`.

**Invariance.** `wM4_zero_smul` (`W₀(γQ) = W₀(Q)`, by induction on `S`, `T`), `termD_smul`
(`termD(γQ, γz) = conj(j(γ, z))^{2λ} termD(Q, z)`), **`integrandD_smul`**: for `f` of weight `2λ`
the integrand `termD(Q, z) f(z) y^{2λ}` is `SL₂(ℤ)`-invariant.

**Domination.** `tsum_norm_termD_le` (`Σ_Q |termD| ≤ kerCv`), `lintegral_unfoldD_lt_top`,
`integrable_integrandD`, `integrable_unfoldD`, `continuous_unfoldD`.

**`integral_fdo_sixteen_eq`**: `∫_{𝒟ᵒ} Σ_{Δ(Q) = 16} termD f y^{2λ} dμ = ∫_ℍ unfoldD dμ`,
`unfoldD = Σ_{c mod 4} termD([0, 4, c], ·) f y^{2λ}`, by Mathlib's
`IsFundamentalDomain.integral_eq_tsum''` for `PSL₂(ℤ)` on `ℍ`.

No named inputs. No novelty is claimed.

**Links reached.** TauCeti's reduction theory of split binary quadratic forms (classes
`[0, n, c]`, `c mod n`) is the orbit decomposition behind Zagier's unfolding over forms of square
discriminant; here it unfolds the Kohnen–Zagier adjoint at `D = 4`.

Sources: Zagier, *Invent. Math.* 30 (1975), §§2–3; Kohnen–Zagier, *Invent. Math.* 64 (1981), §II
`[memory]`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauCeti.BinaryQuadraticForm (smul_a smul_b smul_c discrim_smul splitTriangularForm)

/-! ## The weight `W₀` is a class invariant -/

section Invariance

theorem S_smul_form (Q : BQF) :
    (ModularGroup.S • Q) = (⟨Q.c, -Q.b, Q.a⟩ : BQF) := by
  ext <;> simp

theorem T_smul_form (Q : BQF) :
    (ModularGroup.T • Q) = (⟨Q.a, Q.b - 2 * Q.a, Q.a - Q.b + Q.c⟩ : BQF) := by
  ext <;> simp

/-- **`W₀` is `SL₂(ℤ)`-invariant on forms** (from `wM4_formS`, `wM4_formT` and
`⟨S, T⟩ = SL₂(ℤ)`). -/
theorem wM4_zero_smul (γ : SL(2, ℤ)) (Q : BQF) :
    wM4 0 (γ • Q).a (γ • Q).b (γ • Q).c = wM4 0 Q.a Q.b Q.c := by
  have hg : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  induction hg using Subgroup.closure_induction generalizing Q with
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [S_smul_form]
      exact wM4_formS 0 Q.a Q.b Q.c (Or.inl rfl)
    · rw [T_smul_form]
      have h := wM4_formT 0 Q.a (Q.b - 2 * Q.a) (Q.a - Q.b + Q.c) (Or.inl rfl)
      rw [show 2 * Q.a + (Q.b - 2 * Q.a) = Q.b by ring,
        show Q.a + (Q.b - 2 * Q.a) + (Q.a - Q.b + Q.c) = Q.c by ring] at h
      exact h.symm
  | one => rw [one_smul]
  | mul g h _ _ ihg ihh => rw [mul_smul, ihg, ihh]
  | inv g _ ihg =>
    have := ihg (g⁻¹ • Q)
    rw [smul_inv_smul] at this
    exact this.symm

/-- `qz` is `Q(z, 1)/y²`. -/
theorem qz_eq_evalC (Q : BQF) (z : ℍ) :
    qz z.re z.im Q.a Q.b Q.c = evalC Q z / (z.im : ℂ) ^ 2 := by
  have hz : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im (z : ℂ)).symm
  rw [qz, evalC, hz]

/-- `termD` in the language of `ThetaKernel`: `W₀(Q) (Q(z,1)/y²)^λ e^{−π(v/4)(Δ + 2Q_z²)/2}`. -/
theorem termD_eq (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) :
    termD lam v Q z = (wM4 0 Q.a Q.b Q.c : ℂ) * ((evalC Q z / (z.im : ℂ) ^ 2) ^ lam *
      cexp (((-(π * (v / 4) * (Q.discrim + 2 * hypR Q z ^ 2) / 2)) : ℝ) : ℂ)) := by
  rw [termD, qz_eq_evalC]
  congr 3
  rw [sgExp, hypR, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  push_cast
  field_simp
  ring

theorem hypR_smul (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) : hypR (γ • Q) (γ • z) = hypR Q z := by
  have h := hyp_smul γ z Q
  rw [hyp_eq_hypR, hyp_eq_hypR] at h
  exact_mod_cast h

theorem im_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    (((γ • z : ℍ).im : ℝ) : ℂ) = (z.im : ℂ) / (jF γ z * conj (jF γ z)) := by
  have h := imC_smul γ z
  rw [imC_eq, imC_eq] at h
  simp only [UpperHalfPlane.coe_im] at h
  rw [← h, mul_div_cancel_right₀ _ (jF_mul_conj_ne_zero γ z)]

/-- **The kernel term moves with `z`**: `termD(γQ, γz) = \overline{(rz + s)}^{2λ} termD(Q, z)`. -/
theorem termD_smul (lam : ℕ) (v : ℝ) (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) :
    termD lam v (γ • Q) (γ • z) = conj (jF γ z) ^ (2 * lam) * termD lam v Q z := by
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have he : evalC (γ • Q) (γ • z : ℍ) = evalC Q z / jF γ z ^ 2 := by
    rw [← evalC_smul γ z Q, mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]
  have hq : evalC (γ • Q) (γ • z : ℍ) / (((γ • z : ℍ).im : ℝ) : ℂ) ^ 2 =
      conj (jF γ z) ^ 2 * (evalC Q z / (z.im : ℂ) ^ 2) := by
    rw [he, im_smul_eq]
    field_simp
  rw [termD_eq, termD_eq, wM4_zero_smul, discrim_smul, hypR_smul, hq, mul_pow, ← pow_mul,
    mul_comm 2 lam]
  ring

end Invariance

/-! ## The integrand on `𝒟ᵒ` is `SL₂(ℤ)`-invariant -/

section Integrand

variable {lam : ℕ} {k : ℤ}

/-- `f(γz) = (rz + s)^k f(z)` for a level-one cusp form. -/
theorem cuspForm_smul (f : CuspForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) = jF γ z ^ k * f z := by
  have hmem : Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn'' f hmem z
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z = jF γ z := by
    simp [UpperHalfPlane.denom, jF]
  rw [hd] at h
  exact h

/-- The integrand `termD(Q, z) f(z) y^{2λ}` of stage (d1). -/
noncomputable def integrandD (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (Q : BQF) (z : ℍ) : ℂ :=
  termD lam v Q z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)

/-- **Invariance of the integrand**: for `f` of weight `2λ`,
`termD(γQ, γz) f(γz) Im(γz)^{2λ} = termD(Q, z) f(z) y^{2λ}`. -/
theorem integrandD_smul (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (v : ℝ) (γ : SL(2, ℤ))
    (Q : BQF) (z : ℍ) : integrandD lam v f (γ • Q) (γ • z) = integrandD lam v f Q z := by
  subst hk
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hp : jF γ z ^ ((2 : ℤ) * lam) = jF γ z ^ (2 * lam) := by
    rw [show ((2 : ℤ) * lam) = ((2 * lam : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [integrandD, integrandD, termD_smul, cuspForm_smul, hp]
  have hI : ((((γ • z : ℍ).im ^ (2 * lam) : ℝ)) : ℂ) =
      ((z.im ^ (2 * lam) : ℝ) : ℂ) / (jF γ z * conj (jF γ z)) ^ (2 * lam) := by
    push_cast
    rw [im_smul_eq, div_pow]
  rw [hI]
  field_simp
  rw [mul_pow]
  ring

end Integrand

/-! ## The forms of discriminant `16`: `⊔_{c mod 4} SL₂(ℤ)·[0, 4, c]`, acting freely mod `±1` -/

section Orbits

/-- `[0, 4, c] = Y(4X + cY)`. -/
def sixteenForm (c : ℤ) : BQF := ⟨0, 4, c⟩

theorem sixteenForm_eq (c : ℤ) : sixteenForm c = splitTriangularForm 4 c := by rfl

theorem discrim_sixteenForm (c : ℤ) : (sixteenForm c).discrim = 16 := by
  rw [sixteenForm_eq, TauCeti.BinaryQuadraticForm.discrim_splitTriangularForm]
  norm_num

theorem center_smul_form {z : SL(2, ℤ)} (hz : z ∈ Subgroup.center SL(2, ℤ)) (Q : BQF) :
    z • Q = Q := by
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hz with rfl | rfl
  · exact one_smul _ _
  · ext <;> simp [smul_a, smul_b, smul_c]

/-- The orbit map `(g, c) ↦ g⁻¹ · [0, 4, c]` on `PSL₂(ℤ) × ℤ/4`. -/
noncomputable def orbitD (p : PSL(2, ℤ) × Fin 4) : BQF :=
  (p.1.out : SL(2, ℤ))⁻¹ • sixteenForm (p.2 : ℕ)

theorem discrim_orbitD (p : PSL(2, ℤ) × Fin 4) : (orbitD p).discrim = 16 := by
  rw [orbitD, discrim_smul, discrim_sixteenForm]

theorem orbitD_injective : Function.Injective orbitD := by
  rintro ⟨g, c⟩ ⟨g', c'⟩ h
  simp only [orbitD] at h
  have h1 : (g'.out * g.out⁻¹) • sixteenForm (c : ℕ) = sixteenForm (c' : ℕ) := by
    rw [mul_smul, h, smul_inv_smul]
  have hdvd := (TauCeti.BinaryQuadraticForm.exists_smul_splitTriangularForm_eq_iff 4 _ _).mp
    ⟨_, h1⟩
  have hcc : c = c' := by
    have hc := c.isLt
    have hc' := c'.isLt
    apply Fin.ext
    omega
  subst hcc
  have h2 := (TauCeti.BinaryQuadraticForm.smul_splitTriangularForm_eq_self_iff
    (by norm_num : (4 : ℤ) ≠ 0) _).mp h1
  have hc : g.out⁻¹ * g'.out ∈ Subgroup.center SL(2, ℤ) := by
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    rcases h2 with h2 | h2
    · left
      rw [mul_inv_eq_one] at h2
      rw [h2, inv_mul_cancel]
    · right
      have : g'.out = -g.out := by
        rw [mul_inv_eq_iff_eq_mul] at h2
        rw [h2, neg_mul, one_mul]
      rw [this, mul_neg, inv_mul_cancel]
  have hgg : g = g' := by
    rw [← QuotientGroup.out_eq' g, ← QuotientGroup.out_eq' g']
    exact QuotientGroup.eq.mpr hc
  rw [hgg]

theorem orbitD_surjective {Q : BQF} (hQ : Q.discrim = 16) : ∃ p, orbitD p = Q := by
  obtain ⟨γ, c, hc0, hc4, hγ⟩ :=
    TauCeti.BinaryQuadraticForm.exists_smul_eq_splitTriangularForm_of_discrim_eq_sq Q
      (s := 4) (by norm_num) (by rw [hQ]; norm_num)
  have hc4' : c < 4 := by simpa using hc4
  refine ⟨((γ : PSL(2, ℤ)), ⟨c.toNat, by omega⟩), ?_⟩
  obtain ⟨z, hz, hout⟩ : ∃ z ∈ Subgroup.center SL(2, ℤ),
      ((γ : PSL(2, ℤ)).out : SL(2, ℤ)) = γ * z := by
    have h := QuotientGroup.mk_out_eq_mul (Subgroup.center SL(2, ℤ)) γ
    obtain ⟨⟨z, hz⟩, hz'⟩ := h
    exact ⟨z, hz, hz'⟩
  simp only [orbitD]
  have hcn : (((c.toNat : ℕ) : ℤ)) = c := Int.toNat_of_nonneg hc0
  rw [hout, hcn, sixteenForm_eq, ← hγ,
    mul_inv_rev, mul_smul, inv_smul_smul, center_smul_form (Subgroup.inv_mem _ hz)]

/-- **The classes of discriminant `16`**: `PSL₂(ℤ) × ℤ/4 ≃ {Q : Δ(Q) = 16}`,
`(g, c) ↦ g⁻¹[0, 4, c]` (Tau Ceti's split classification and stabiliser `±1`). -/
noncomputable def orbitDEquiv : PSL(2, ℤ) × Fin 4 ≃ {Q : BQF // Q.discrim = 16} :=
  Equiv.ofBijective (fun p ↦ ⟨orbitD p, discrim_orbitD p⟩)
    ⟨fun _ _ h ↦ orbitD_injective (congrArg Subtype.val h),
      fun Q ↦ (orbitD_surjective Q.2).imp fun _ hp ↦ Subtype.ext hp⟩

/-- `Σ_{Δ(Q) = 16} φ(Q) = Σ_{(g, c)} φ(g⁻¹[0, 4, c])` for any `φ`. -/
theorem tsum_sixteen_eq (φ : BQF → ℂ) :
    ∑' Q : BQF, (if Q.discrim = 16 then φ Q else 0) = ∑' p : PSL(2, ℤ) × Fin 4, φ (orbitD p) := by
  have h1 : ∑' Q : BQF, (if Q.discrim = 16 then φ Q else 0) =
      ∑' Q : {Q : BQF // Q.discrim = 16}, φ Q := by
    rw [show (∑' Q : {Q : BQF // Q.discrim = 16}, φ Q) =
      ∑' Q : ({Q : BQF | Q.discrim = 16} : Set BQF), φ Q from rfl, tsum_subtype]
    exact tsum_congr fun Q ↦ by simp [Set.indicator_apply]
  rw [h1, ← orbitDEquiv.tsum_eq]
  rfl

/-- The same reindexing for `ℝ≥0∞`-valued `φ`. -/
theorem tsum_orbitD_le (φ : BQF → ENNReal) :
    ∑' p : PSL(2, ℤ) × Fin 4, φ (orbitD p) ≤ ∑' Q : BQF, φ Q :=
  tsum_comp_le_tsum_of_injective orbitD_injective φ

end Orbits

/-! ## Stage (d2): the unfolding of `𝒟ᵒ` to `ℍ` -/

section Unfold

variable {lam : ℕ} {v : ℝ}

/-- The majorant of the kernel terms at `z`, from `norm_qz_pow_mul_le` (`y₀ = Im z`). -/
theorem norm_termD_le (lam : ℕ) (hv : 0 < v) {z : ℍ} {y₀ M : ℝ} (hy₀ : 0 < y₀)
    (hy : y₀ ≤ z.im) (hM : majK z ≤ M) (Q : BQF) :
    ‖termD lam v Q z‖ ≤ lam.factorial * (Real.exp ((0 + 1) ^ 2 / (π * (v / 4) * y₀ ^ 2)) *
      Real.exp (-(π * (v / 4) / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
  have hv4 : 0 < v / 4 := by positivity
  have hb := norm_qz_pow_mul_le (τ := ((v / 4 : ℝ) : ℂ) * I) (z := z) (w := 0) (S := 0) hv4 hy₀
    ⟨by simp, hy, hM, by simp⟩ lam Q
  have hre : (((v / 4 : ℝ) : ℂ) * I).re = 0 := by simp
  have him : (((v / 4 : ℝ) : ℂ) * I).im = v / 4 := by simp
  rw [hre, him] at hb
  have hW : ‖(wM4 0 Q.a Q.b Q.c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast abs_wM4_le 0 Q.a Q.b Q.c
  rw [termD, norm_mul]
  exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

theorem summable_norm_termD (lam : ℕ) (hv : 0 < v) (z : ℍ) :
    Summable fun Q : BQF ↦ ‖termD lam v Q z‖ := by
  have hM := majK_pos z
  have hδ : 0 < π * (v / 4) / (4 * majK z) := by positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_termD_le lam hv z.im_pos le_rfl le_rfl)
    (((summable_gauss3 hδ).mul_left _).mul_left _)

/-- On `𝒟ᵒ`: `Σ_Q |termD(Q, z)| ≤ kerCv(v/4, λ, y)`. -/
theorem tsum_norm_termD_le (lam : ℕ) (hv : 0 < v) {z : ℍ} (hx : |z.re| ≤ 1 / 2)
    (hy : 1 / 2 ≤ z.im) : ∑' Q : BQF, ‖termD lam v Q z‖ ≤ kerCv (v / 4) lam z.im := by
  set M := 14 + 5 * z.im ^ 2
  have hM : 0 < M := by positivity
  have hv4 : 0 < v / 4 := by positivity
  have hδ : 0 < π * (v / 4) / (4 * M) := by positivity
  have hmaj := norm_termD_le lam hv (by norm_num : (0 : ℝ) < 1 / 2) hy (majK_le hx hy) (M := M)
  refine (Summable.tsum_le_tsum hmaj (summable_norm_termD lam hv z)
    (((summable_gauss3 hδ).mul_left _).mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_mul_left]
  have hg := tsum_gauss3_le hδ
  unfold kerCv
  have e1 : (0 + 1) ^ 2 / (π * (v / 4) * (1 / 2) ^ 2) = 4 / (π * (v / 4)) := by
    field_simp; norm_num
  have e2 : 2 / (π * (v / 4) / (4 * M)) = 8 * M / (π * (v / 4)) := by field_simp; ring
  rw [e1]
  rw [e2] at hg
  gcongr

theorem continuous_termD (lam : ℕ) (hv : 0 < v) (Q : BQF) :
    Continuous fun z : ℍ ↦ termD lam v Q z := by
  have h := (continuous_kerTerm lam 0 Q).comp
    ((continuous_const (y := ptUV 0 hv)).prodMk (continuous_id (X := ℍ)))
  convert h using 1
  funext z
  simp only [Function.comp_apply, termD, ptUV_div_re, ptUV_div_im, zero_div, id_eq]

theorem continuous_integrandD (lam : ℕ) (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k) (Q : BQF) :
    Continuous fun z : ℍ ↦ integrandD lam v f Q z := by
  have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
  exact ((continuous_termD lam hv Q).mul (continuous_cuspForm f)).mul hw

/-- The unfolded integrand `G(z) = Σ_{c mod 4} termD([0, 4, c], z) f(z) y^{2λ}`. -/
noncomputable def unfoldD (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ c : Fin 4, integrandD lam v f (sixteenForm (c : ℕ)) z

theorem psl_smul_eq_out (g : PSL(2, ℤ)) (z : ℍ) : g • z = (g.out : SL(2, ℤ)) • z := by
  conv_lhs => rw [← QuotientGroup.out_eq' g]
  rfl

theorem integrandD_psl_smul {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (g : PSL(2, ℤ))
    (c : Fin 4) (z : ℍ) :
    integrandD lam v f (sixteenForm (c : ℕ)) (g • z) = integrandD lam v f (orbitD (g, c)) z := by
  rw [psl_smul_eq_out, orbitD]
  conv_lhs => rw [← smul_inv_smul (g.out : SL(2, ℤ)) (sixteenForm (c : ℕ))]
  exact integrandD_smul hk f v _ _ z

theorem integrandD_eq (f : ℍ → ℂ) (Q : BQF) (z : ℍ) :
    integrandD lam v f Q z = termD lam v Q z * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
  rw [integrandD, mul_assoc]

/-- **The orbit sum**: `Σ_{g ∈ PSL₂(ℤ)} G(gz) = (Σ_{Δ(Q) = 16} termD(Q, z)) f(z) y^{2λ}`. -/
theorem tsum_unfoldD_smul {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (hv : 0 < v)
    (z : ℍ) : ∑' g : PSL(2, ℤ), unfoldD lam v f (g • z) =
      (∑' Q : BQF, if Q.discrim = 16 then termD lam v Q z else 0) * f z *
        ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hs : Summable fun p : PSL(2, ℤ) × Fin 4 ↦ integrandD lam v f (orbitD p) z := by
    simp only [integrandD_eq]
    exact (((summable_norm_termD lam hv z).of_norm).comp_injective orbitD_injective).mul_right _
  simp only [unfoldD, integrandD_psl_smul hk f]
  have h1 : ∑' g : PSL(2, ℤ), ∑ c : Fin 4, integrandD lam v f (orbitD (g, c)) z =
      ∑' p : PSL(2, ℤ) × Fin 4, integrandD lam v f (orbitD p) z := by
    rw [hs.tsum_prod' fun g ↦ (hs.comp_injective (Prod.mk_right_injective g))]
    exact tsum_congr fun g ↦ (tsum_fintype _).symm
  rw [h1, mul_assoc, tsum_sixteen_eq]
  simp only [integrandD_eq]
  rw [tsum_mul_right]

/-- On `𝒟ᵒ`: `Σ_Q ‖termD(Q, z) f(z) y^{2λ}‖ₑ ≤ K` for an explicit `K`. -/
theorem tsum_enorm_integrandD_le {k : ℤ} (f : CuspForm 𝒮ℒ k) (hv : 0 < v) {Cf : ℝ}
    (hCf0 : 0 ≤ Cf) (hCf : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ Cf * Real.exp (-(2 * π * z.im)))
    {z : ℍ} (hz : z ∈ ModularGroup.fdo) :
    ∑' Q : BQF, ‖integrandD lam v f Q z‖ₑ ≤ ENNReal.ofReal
      (lam.factorial * Real.exp (4 / (π * (v / 4))) * (12 + 488 / (π * (v / 4))) ^ 3 * Cf *
        ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hy0 := z.im_pos
  have hs := summable_norm_termD lam hv z
  have hnorm : ∀ Q, ‖integrandD lam v f Q z‖ = ‖termD lam v Q z‖ * (‖f z‖ * z.im ^ (2 * lam)) :=
    fun Q ↦ by
      rw [integrandD_eq, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
  have hs' : Summable fun Q ↦ ‖integrandD lam v f Q z‖ := by
    simp only [hnorm]; exact hs.mul_right _
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs']
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hnorm]
  rw [tsum_mul_right]
  have h1 := tsum_norm_termD_le lam hv hx hy
  have h2 := kerCv_mul_norm_le f lam (by positivity : 0 < v / 4) hCf0 hCf hy
  calc (∑' Q : BQF, ‖termD lam v Q z‖) * (‖f z‖ * z.im ^ (2 * lam))
      ≤ kerCv (v / 4) lam z.im * (‖f z‖ * z.im ^ (2 * lam)) := by gcongr
    _ = kerCv (v / 4) lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by ring
    _ ≤ _ := h2

/-- **Integrability of the unfolded terms**: `∫_ℍ Σ_c ‖termD([0, 4, c], z) f(z) y^{2λ}‖ < ∞`,
by unfolding the `ℝ≥0∞`-integral over `PSL₂(ℤ)` and the majorant on `𝒟ᵒ`. -/
theorem lintegral_unfoldD_lt_top {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    ∫⁻ z, ∑ c : Fin 4, ‖integrandD lam v f (sixteenForm (c : ℕ)) z‖ₑ < ⊤ := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk0 f
  have hmeas : ∀ Q, Measurable fun z ↦ ‖integrandD lam v f Q z‖ₑ := fun Q ↦
    (continuous_integrandD lam hv f Q).measurable.eNorm
  rw [ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum'']
  simp only [integrandD_psl_smul hk f]
  rw [← lintegral_tsum fun g ↦ (Finset.measurable_sum _ fun c _ ↦
    (hmeas (orbitD (g, c)))).aemeasurable]
  have hpt : ∀ z ∈ ModularGroup.fdo, ∑' g : PSL(2, ℤ), ∑ c : Fin 4,
      ‖integrandD lam v f (orbitD (g, c)) z‖ₑ ≤ ENNReal.ofReal
        (lam.factorial * Real.exp (4 / (π * (v / 4))) * (12 + 488 / (π * (v / 4))) ^ 3 * Cf *
          ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
    intro z hz
    have e : ∑' g : PSL(2, ℤ), ∑ c : Fin 4, ‖integrandD lam v f (orbitD (g, c)) z‖ₑ =
        ∑' p : PSL(2, ℤ) × Fin 4, ‖integrandD lam v f (orbitD p) z‖ₑ := by
      rw [tsum_prod']
      exact tsum_congr fun g ↦ (tsum_fintype _).symm
    rw [e]
    exact (tsum_orbitD_le fun Q ↦ ‖integrandD lam v f Q z‖ₑ).trans
      (tsum_enorm_integrandD_le f hv hCf0 hCf hz)
  refine (setLIntegral_mono' ModularGroup.isOpen_fdo.measurableSet hpt).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_fdo_ne_top.lt_top

theorem continuous_unfoldD (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    Continuous (unfoldD lam v f) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_integrandD lam hv f _

theorem integrable_integrandD {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k) (f : CuspForm 𝒮ℒ k)
    (hv : 0 < v) (c : Fin 4) : Integrable (integrandD lam v f (sixteenForm (c : ℕ))) := by
  refine ⟨(continuous_integrandD lam hv f _).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) (lintegral_unfoldD_lt_top hk hk0 f hv)
  exact Finset.single_le_sum (f := fun c : Fin 4 ↦ ‖integrandD lam v f (sixteenForm (c : ℕ)) z‖ₑ)
    (fun _ _ ↦ zero_le) (Finset.mem_univ c)

theorem integrable_unfoldD {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k) (f : CuspForm 𝒮ℒ k)
    (hv : 0 < v) : Integrable (unfoldD lam v f) :=
  integrable_finsetSum _ fun c _ ↦ integrable_integrandD hk hk0 f hv c

/-- **Stage (d2), the unfolding**: for `f ∈ S_{2λ}(SL₂(ℤ))` and `v > 0`,
`∫_{𝒟ᵒ} (Σ_{Δ(Q) = 16} termD(Q, z)) f(z) y^{2λ} dμ = ∫_ℍ Σ_{c mod 4} termD([0, 4, c], z) f(z)
y^{2λ} dμ`. -/
theorem integral_fdo_sixteen_eq {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k) (f : CuspForm 𝒮ℒ k)
    (hv : 0 < v) :
    ∫ z in ModularGroup.fdo, (∑' Q : BQF, if Q.discrim = 16 then termD lam v Q z else 0) * f z *
        ((z.im ^ (2 * lam) : ℝ) : ℂ) = ∫ z, unfoldD lam v f z := by
  have hint := integrable_unfoldD hk hk0 f hv
  have hcont := continuous_unfoldD (lam := lam) hv f
  rw [ModularGroup.isFundamentalDomain_fdo.integral_eq_tsum'' _ hint]
  have hfin : ∑' g : PSL(2, ℤ), ∫⁻ z in ModularGroup.fdo, ‖unfoldD lam v f (g • z)‖ₑ ≠ ⊤ := by
    rw [← ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum'' fun z ↦ ‖unfoldD lam v f z‖ₑ]
    exact hint.2.ne
  rw [← integral_tsum (f := fun g z ↦ unfoldD lam v f (g • z))
    (fun g ↦ (hcont.measurable.comp (measurable_const_smul g)).aestronglyMeasurable) hfin]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ ?_
  exact (tsum_unfoldD_smul hk f hv z).symm

end Unfold

end TauTrack.ShimuraKohnen
