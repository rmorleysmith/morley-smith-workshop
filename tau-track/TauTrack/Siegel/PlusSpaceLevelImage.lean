import TauTrack.Siegel.PlusSpaceLevelRank
import TauTrack.Siegel.PlusSpaceLevelCusps

/-!
# The image at odd prime index: `S⁺_{k−½}(Γ₀(4N)) → J^cusp_{k,N}`

Stage 4, open item (i) of `docs/GENUS-TWO-GOALS.md` P2: the converse of `toPlusCuspFormLevel`
(stage 4 and `PlusSpaceLevelCusps.lean`) for `N` an odd prime.

Let `h = Σ c(D) q^D` have weight `k − ½` on `Γ₀(4N)` with the theta multiplier (`k` even), vanish at the
cusps, and satisfy the plus condition `c(D) = 0` unless `−D` is a square mod `4N`. Put
`h_μ(τ) = Σ_{D ≡ −μ² (4N)} c(D)/m(μ) e(Dτ/4N)` for `μ mod 2N` (`m(μ) = 1` if `N ∣ μ`, else `2`) and
`θ_μ(τ, z) = Σ_{r ≡ μ (2N)} e(r²τ/4N + rz)`. Then `φ = Σ_μ h_μ θ_μ` is a Jacobi cusp form of weight `k`
and index `N` with coefficients `c(4Nn − r²)/m(r)`, and `φ ↦ h` and `h ↦ φ` are mutually inverse.

**The `S`-law of `(h_μ)`** is the whole content:
`h_μ(−1/τ) = τ^k (−2Niτ)^{−1/2} Σ_ν e(μν/2N) h_ν(τ)`. It comes from `Γ₀(4N)` alone:
* `γ = (a b; 4N d) ∈ Γ₀(4N)` sends `(τ − d)/4N` to `(−1/τ + a)/4N`, so
  `Σ_μ e(−aμ²/4N) h_μ(−1/τ) = j^{2k−1} Σ_μ e(dμ²/4N) h_μ(τ)`, one relation for each `a` prime to `4N`;
* completing the square turns the candidate right side into `C·gauss(−a)·Σ_μ e(dμ²/4N) h_μ(τ)`;
* the constant is read off from `θ(τ) = Σ q^{r²}` at the same `γ`: its own index-`N` decomposition
  and Poisson summation give `(−2Niτ)^{1/2} = gauss(−a)·j`, with `θ ≠ 0` on `ℍ`. No Gauss sum is
  evaluated;
* the rank lemma (`PlusSpaceLevelRank.lean`) turns the relations into the `S`-law.

The classical statement is Eichler–Zagier (1985), Theorem 5.6, proved there by dimension formulas;
the `Γ₀(4N)` argument is C. H. Kim (Bull. LMS 2006) and Cho–Choie (arXiv:1002.1528, §3). Using `θ` to
supply the Gauss sum is the route taken here.
-/

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti CongruenceSubgroup

variable (N : ℕ)

/-! ## Residues mod `2N` -/

/-- `ℤ/2N × ℤ ≃ ℤ`, `(μ, s) ↦ μ + 2Ns`. -/
def zmodIntEquiv [NeZero N] : ZMod (2 * N) × ℤ ≃ ℤ where
  toFun p := p.1.val + 2 * N * p.2
  invFun r := ((r : ZMod (2 * N)), (r - ((r : ZMod (2 * N)).val : ℤ)) / (2 * N))
  left_inv p := by
    have hc : (((p.1.val : ℤ) + 2 * N * p.2 : ℤ) : ZMod (2 * N)) = p.1 := by
      push_cast
      rw [show (2 * (N : ZMod (2 * N))) = 0 by exact_mod_cast ZMod.natCast_self (2 * N)]
      simp
    have h2N : (2 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
    simp only [hc]
    rw [show (p.1.val : ℤ) + 2 * N * p.2 - p.1.val = 2 * N * p.2 by ring,
      Int.mul_ediv_cancel_left _ h2N]
  right_inv r := by
    have hd := two_mul_dvd_val_sub N (μ := (r : ZMod (2 * N))) (x := r) rfl
    have := Int.mul_ediv_cancel' ((dvd_neg.mpr hd).trans (by rw [neg_sub]))
    simp only
    linarith

/-- **Splitting a series over `ℤ` by residues mod `2N`.** -/
theorem eq_sum_zmod_of_hasSum [NeZero N] {f : ℤ → ℂ} {A : ℂ} (hf : HasSum f A)
    {B : ZMod (2 * N) → ℂ} (hB : ∀ μ : ZMod (2 * N), HasSum (fun s : ℤ ↦ f (μ.val + 2 * N * s)) (B μ)) :
    A = ∑ μ : ZMod (2 * N), B μ := by
  have h1 := ((zmodIntEquiv N).hasSum_iff).mpr hf
  have h2 := h1.prod_fiberwise fun μ ↦ hB μ
  exact h2.unique (hasSum_fintype B)

/-! ## The theta functions `θ_μ` of index `N` -/

/-- The term `e(r²τ/4N + rz)`. -/
noncomputable def thetaIndexTerm (r : ℤ) (τ z : ℂ) : ℂ :=
  cexp (2 * π * I * ((r : ℂ) ^ 2 * τ / (4 * N) + r * z))

/-- `θ_μ(τ, z) = Σ_{r ≡ μ (2N)} e(r²τ/4N + rz) = e(μ²τ/4N + μz) ϑ(μτ + 2Nz, 2Nτ)`. -/
noncomputable def thetaIndex (μ : ℤ) (τ z : ℂ) : ℂ :=
  cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * z)) *
    jacobiTheta₂ (μ * τ + 2 * N * z) (2 * N * τ)

theorem im_two_mul_natCast_pos [NeZero N] {τ : ℂ} (hτ : 0 < τ.im) : 0 < (2 * (N : ℂ) * τ).im := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have : (2 * (N : ℂ) * τ).im = 2 * N * τ.im := by simp
  rw [this]; positivity

theorem hasSum_thetaIndex [NeZero N] (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun s : ℤ ↦ thetaIndexTerm N (μ + 2 * N * s) τ z) (thetaIndex N μ τ z) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := (hasSum_jacobiTheta₂_term (μ * τ + 2 * N * z) (im_two_mul_natCast_pos N hτ)).mul_left
    (cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * z)))
  unfold thetaIndex
  convert h using 1
  funext s
  unfold thetaIndexTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem phase4N_two_mul_congr [NeZero N] (μ : ZMod (2 * N)) (s ν : ℤ) :
    phase4N N (2 * (μ.val : ℤ) * ν) = phase4N N (2 * ((μ.val : ℤ) + 2 * N * s) * ν) :=
  phase4N_congr N ⟨-(s * ν), by ring⟩

theorem phase4N_sq_add_congr [NeZero N] (μ : ZMod (2 * N)) (s t : ℤ) :
    phase4N N (t * (μ.val : ℤ) ^ 2) = phase4N N (t * ((μ.val : ℤ) + 2 * N * s) ^ 2) := by
  apply phase4N_congr
  rw [← mul_sub]
  exact (four_mul_dvd_sq_sub_sq N ⟨-s, by ring⟩).mul_left t

/-- **The twisted sum**: `Σ_{μ mod 2N} e(μν/2N) θ_μ(τ, z) = ϑ(z + ν/2N, τ/2N)`. -/
theorem jacobiTheta₂_eq_sum_thetaIndex [NeZero N] (ν : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ (z + ν / (2 * N)) (τ / (2 * N)) =
      ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν) * thetaIndex N μ.val τ z := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hh : 0 < (τ / (2 * N)).im := by
    have : (τ / (2 * N)).im = τ.im / (2 * N) := by
      rw [show (2 * (N : ℂ)) = ((2 * N : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    rw [this]; positivity
  refine eq_sum_zmod_of_hasSum N (hasSum_jacobiTheta₂_term _ hh) fun μ ↦ ?_
  have h := (hasSum_thetaIndex N μ.val hτ z).mul_left (phase4N N (2 * μ.val * ν))
  convert h using 1
  funext s
  rw [phase4N_two_mul_congr N μ s ν]
  unfold jacobiTheta₂_term thetaIndexTerm phase4N
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem im_neg_inv_pos_level {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [Complex.div_im]
  simp only [neg_re, one_re, neg_im, one_im, neg_zero, zero_mul, zero_div, neg_mul, one_mul,
    zero_sub, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.mpr hτ0)

/-- **The `S`-law of the thetas, twisted form**: from the functional equation of `ϑ`,
`Σ_{μ mod 2N} e(μν/2N) θ_μ(−1/τ, z/τ) = (−2Niτ)^{1/2} e(Nz²/τ) θ_ν(τ, z)`. -/
theorem sum_thetaIndex_S [NeZero N] (ν : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν) * thetaIndex N μ.val (-1 / τ) (z / τ) =
      (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (N * z ^ 2 / τ)) *
        thetaIndex N ν τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← jacobiTheta₂_eq_sum_thetaIndex N ν (im_neg_inv_pos_level hτ) (z / τ),
    show z / τ + ν / (2 * N) = (2 * N * z + ν * τ) / (2 * N * τ) by field_simp,
    show (-1 / τ) / (2 * N) = -1 / (2 * N * τ) by field_simp,
    jacobiTheta₂_S (im_two_mul_natCast_pos N hτ)]
  have e : cexp (π * I * (2 * N * z + ν * τ) ^ 2 / (2 * N * τ)) =
      cexp (2 * π * I * (N * z ^ 2 / τ)) * cexp (2 * π * I * ((ν : ℂ) ^ 2 * τ / (4 * N) + ν * z)) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  unfold thetaIndex
  rw [e, show 2 * N * z + ν * τ = ν * τ + 2 * N * z by ring]
  ring

/-- **`θ` split by residues mod `2N`**: `θ((x + t)/4N) = Σ_{μ mod 2N} e(tμ²/4N) θ_μ(x, 0)`, with
`θ(y) = Σ_r e(r²y) = jacobiTheta(2y)`. -/
theorem jacobiTheta_eq_sum_thetaIndex [NeZero N] (t : ℤ) {x : ℂ} (hx : 0 < x.im) :
    jacobiTheta (2 * ((x + t) / (4 * N))) =
      ∑ μ : ZMod (2 * N), phase4N N (t * (μ.val : ℤ) ^ 2) * thetaIndex N μ.val x 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hh : 0 < (2 * ((x + t) / (4 * N))).im := by
    have : (2 * ((x + t) / (4 * N))).im = x.im / (2 * N) := by
      rw [show 2 * ((x + t) / (4 * N)) = (x + t) / ((2 * N : ℝ) : ℂ) by push_cast; field_simp; ring,
        Complex.div_ofReal_im]
      simp
    rw [this]; positivity
  rw [jacobiTheta_eq_jacobiTheta₂]
  refine eq_sum_zmod_of_hasSum N (hasSum_jacobiTheta₂_term _ hh) fun μ ↦ ?_
  have h := (hasSum_thetaIndex N μ.val hx 0).mul_left (phase4N N (t * (μ.val : ℤ) ^ 2))
  convert h using 1
  funext s
  rw [phase4N_sq_add_congr N μ s t]
  unfold jacobiTheta₂_term thetaIndexTerm phase4N
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-! ## Kohnen's plus space at level `4N` -/

/-- **Cusp forms in the plus space at level `4N`**: `h = Σ c(D) q^D` with
* `c(D) = 0` for `D ≤ 0`, and unless `−D` is a square mod `4N`;
* `h(γz) = j(γ, z)^{2k−1} h(z)` on `Γ₀(4N)`, with the theta multiplier `j = θ(γz)/θ(z)`;
* `‖h(γz)‖² / |cz + d|^{2k−1} → 0` at `i∞` for every `γ ∈ SL₂(ℤ)`.

At `N = 1` this is `PlusCuspForm` (`PlusSpaceCusps.lean`). -/
structure PlusCuspFormLevel (N : ℕ) [NeZero N] (k : ℤ) where
  /-- The coefficients `c(D)` of `h = Σ c(D) q^D`. -/
  coeff : ℤ → ℂ
  qsummable : QSummable coeff
  coeff_nonpos : ∀ D ≤ 0, coeff D = 0
  coeff_plus : ∀ D, coeff D ≠ 0 → ∃ μ : ZMod (2 * N), (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0
  transform : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (4 * N) → ∀ z : ℍ,
    qser coeff (γ • z : ℍ) = thetaAutomorphy γ z ^ (2 * k - 1) * qser coeff z
  zero_at_cusps : ∀ γ : SL(2, ℤ),
    Tendsto (normSlashSq k (qser coeff) γ) UpperHalfPlane.atImInfty (𝓝 0)

variable {k : ℤ}

/-- **`φ ↦ h` at level `4N`**: a Jacobi cusp form of even weight `k = 2m ≥ 4` and index `N` gives a
plus cusp form of weight `k − ½` on `Γ₀(4N)` (stage 4 and `PlusSpaceLevelCusps.lean`). -/
noncomputable def toPlusCuspFormLevel [NeZero N] {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m)
    (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) : PlusCuspFormLevel N k where
  coeff := cStar N c
  qsummable := qsummable_cStar N φ hc
  coeff_nonpos := fun _ hD ↦ cStar_eq_zero_of_cusp N hcusp hD
  coeff_plus := fun D hD ↦ by
    by_contra hne
    push Not at hne
    exact hD (cStar_eq_zero N c hne)
  transform := fun _ hγ z ↦ qser_cStar_smul N φ hc ⟨m, by omega⟩ hγ z
  zero_at_cusps := tendsto_normSlashSq_cStar N hkm hm φ hc hcusp

theorem toPlusCuspFormLevel_coeff [NeZero N] {m : ℕ} (hkm : k = 2 * m) (hm : 2 ≤ m)
    (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) :
    (toPlusCuspFormLevel N hkm hm φ hc hcusp).coeff = cStar N c := rfl

/-! ## Square classes mod `4N` -/

/-- `μ = −μ` in `ℤ/2N` iff `N ∣ μ`. -/
theorem eq_neg_iff_dvd_val [NeZero N] (μ : ZMod (2 * N)) : μ = -μ ↔ (N : ℤ) ∣ μ.val := by
  constructor
  · intro h
    have h0 : (((μ.val : ℤ) + μ.val : ℤ) : ZMod (2 * N)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      nth_rewrite 2 [h]
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    push_cast at h0
    obtain ⟨l, hl⟩ := h0
    exact ⟨l, by linarith⟩
  · rintro ⟨l, hl⟩
    exact eq_neg_of_two_mul_dvd_add N ⟨l, by rw [hl]; ring⟩

theorem rootCount_neg_val [NeZero N] (μ : ZMod (2 * N)) :
    rootCount N (-μ).val = rootCount N μ.val := by
  have hd : (N : ℤ) ∣ ((-μ).val : ℤ) - (-(μ.val : ℤ)) :=
    dvd_trans ⟨2, by ring⟩ (two_mul_dvd_val_sub N (neg_val_cast N μ))
  unfold rootCount
  have : (N : ℤ) ∣ ((-μ).val : ℤ) ↔ (N : ℤ) ∣ (μ.val : ℤ) := by
    constructor
    · intro h
      have := dvd_sub h hd
      simpa using this
    · intro h
      have := dvd_add hd (dvd_neg.mpr h)
      simpa using this
  simp only [this]

theorem emod_add_neg_val_sq [NeZero N] (D : ℤ) (μ : ZMod (2 * N)) :
    (D + ((-μ).val : ℤ) ^ 2) % (4 * N) = (D + (μ.val : ℤ) ^ 2) % (4 * N) := by
  have h4 := four_mul_dvd_sq_sub_sq N (two_mul_dvd_val_sub N (neg_val_cast N μ))
  rw [neg_sq] at h4
  refine Int.modEq_iff_dvd.mpr ?_
  rw [show D + (μ.val : ℤ) ^ 2 - (D + ((-μ).val : ℤ) ^ 2) =
    -(((-μ).val : ℤ) ^ 2 - (μ.val : ℤ) ^ 2) by ring]
  exact dvd_neg.mpr h4

/-- **Each square class is hit `m(μ)` times**: if `−D ≡ μ₀² (4N)` and `N` is `1` or prime, then
`Σ_{μ mod 2N, μ² ≡ −D} 1/m(μ) = 1`. -/
theorem sum_inv_rootCount [NeZero N] (hN : N = 1 ∨ N.Prime) {D : ℤ} {μ₀ : ZMod (2 * N)}
    (h0 : (D + (μ₀.val : ℤ) ^ 2) % (4 * N) = 0) :
    ∑ μ : ZMod (2 * N), (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then 1 / rootCount N μ.val else 0) =
      1 := by
  classical
  have hiff : ∀ μ : ZMod (2 * N), (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 ↔ μ = μ₀ ∨ μ = -μ₀ := by
    intro μ
    constructor
    · intro h
      have h3 : (4 * N : ℤ) ∣ (μ.val : ℤ) ^ 2 - (μ₀.val : ℤ) ^ 2 := by
        have := dvd_sub (Int.dvd_of_emod_eq_zero h) (Int.dvd_of_emod_eq_zero h0)
        convert this using 1
        ring
      rcases dvd_sub_or_dvd_add_of_sq hN h3 with h' | h'
      · exact Or.inl (eq_of_two_mul_dvd_sub N h')
      · exact Or.inr (eq_neg_of_two_mul_dvd_add N h')
    · rintro (rfl | rfl)
      · exact h0
      · rw [emod_add_neg_val_sq]
        exact h0
  have hterm : ∀ μ : ZMod (2 * N),
      (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then 1 / rootCount N μ.val else 0) =
        if μ = μ₀ ∨ μ = -μ₀ then 1 / rootCount N μ₀.val else 0 := by
    intro μ
    by_cases h : μ = μ₀ ∨ μ = -μ₀
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ((hiff μ).mpr h) h'), ite_eq_left_iff.mpr
        (fun h' ↦ absurd h h')]
      rcases h with rfl | rfl
      · rfl
      · rw [rootCount_neg_val]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd ((hiff μ).mp h') h), ite_eq_right_iff.mpr
        (fun h' ↦ absurd h' h)]
  rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ]
  by_cases hb : μ₀ = -μ₀
  · have h1 : rootCount N μ₀.val = 1 := by
      unfold rootCount
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ((eq_neg_iff_dvd_val N μ₀).mp hb) h]
    rw [← hb, h1]
    simp
  · have h2 : rootCount N μ₀.val = 2 := by
      unfold rootCount
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ((eq_neg_iff_dvd_val N μ₀).mpr h) hb]
    have hsplit : ∀ μ : ZMod (2 * N), (if μ = μ₀ ∨ μ = -μ₀ then 1 / rootCount N μ₀.val else 0) =
        (if μ = μ₀ then (1 / 2 : ℂ) else 0) + (if μ = -μ₀ then (1 / 2 : ℂ) else 0) := by
      intro μ
      rw [h2]
      by_cases h1 : μ = μ₀
      · subst h1
        simp [hb]
      · by_cases h3 : μ = -μ₀
        · subst h3
          simp [h1]
        · simp [h1, h3]
    rw [Finset.sum_congr rfl fun μ _ ↦ hsplit μ, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    norm_num

/-! ## The components `h_μ` -/

/-- `c` cut to `D ≡ −μ² (4N)` and divided by `m(μ)`. -/
noncomputable def levelPart [NeZero N] (b : ℤ → ℂ) (μ : ZMod (2 * N)) (D : ℤ) : ℂ :=
  if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then b D / rootCount N μ.val else 0

theorem norm_levelPart_le [NeZero N] (b : ℤ → ℂ) (μ : ZMod (2 * N)) (D : ℤ) :
    ‖levelPart N b μ D‖ ≤ ‖b D‖ := by
  unfold levelPart rootCount
  split_ifs
  · rw [div_one]
  · rw [norm_div, Complex.norm_two]
    linarith [norm_nonneg (b D)]
  · simp

theorem qsummable_levelPart [NeZero N] {b : ℤ → ℂ} (hb : QSummable b) (μ : ZMod (2 * N)) :
    QSummable (levelPart N b μ) :=
  fun y hy ↦ (hb y hy).of_nonneg_of_le (fun _ ↦ by positivity)
    (fun D ↦ mul_le_mul_of_nonneg_right (norm_levelPart_le N b μ D) (Real.exp_pos _).le)

theorem levelPart_nonpos [NeZero N] {b : ℤ → ℂ} (hb0 : ∀ D ≤ 0, b D = 0) (μ : ZMod (2 * N)) :
    ∀ D ≤ 0, levelPart N b μ D = 0 :=
  fun D hD ↦ by simp [levelPart, hb0 D hD]

theorem levelPart_neg [NeZero N] (b : ℤ → ℂ) (μ : ZMod (2 * N)) :
    levelPart N b (-μ) = levelPart N b μ := by
  funext D
  unfold levelPart
  rw [emod_add_neg_val_sq, rootCount_neg_val]

theorem im_div_four_mul_pos [NeZero N] {x : ℂ} (hx : 0 < x.im) : 0 < (x / (4 * N)).im := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have : (x / (4 * N)).im = x.im / (4 * N) := by
    rw [show (4 * (N : ℂ)) = ((4 * N : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
  rw [this]; positivity

theorem im_add_intCast_div_pos [NeZero N] {x : ℂ} (hx : 0 < x.im) (t : ℤ) :
    0 < ((x + t) / (4 * N)).im :=
  im_div_four_mul_pos N (by simpa using hx)

/-- `γ = (a b; 4N d) ∈ Γ₀(4N)`. -/
def gammaLevel {a b d : ℤ} (h : a * d - 4 * N * b = 1) : SL(2, ℤ) :=
  ⟨!![a, b; 4 * N, d], by rw [Matrix.det_fin_two_of]; linarith⟩

theorem gammaLevel_mem {a b d : ℤ} (h : a * d - 4 * N * b = 1) : gammaLevel N h ∈ Gamma0 (4 * N) := by
  rw [mem_Gamma0_iff_dvd]
  simp [gammaLevel]

/-- The point `(τ − d)/4N ∈ ℍ`. -/
noncomputable def wPoint [NeZero N] {τ : ℂ} (hτ : 0 < τ.im) (d : ℤ) : ℍ :=
  ⟨(τ + ((-d : ℤ) : ℂ)) / (4 * N), im_add_intCast_div_pos N hτ (-d)⟩

/-- **`γ` sends `(τ − d)/4N` to `(−1/τ + a)/4N`.** -/
theorem coe_gammaLevel_smul [NeZero N] {a b d : ℤ} (h : a * d - 4 * N * b = 1) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ((gammaLevel N h • wPoint N hτ d : ℍ) : ℂ) = (-1 / τ + a) / (4 * N) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hh : (a : ℂ) * d - 4 * N * b = 1 := by exact_mod_cast h
  rw [coe_SL_smul]
  simp only [gammaLevel, wPoint, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, UpperHalfPlane.coe_mk]
  push_cast
  rw [show 4 * (N : ℂ) * ((τ + -d) / (4 * N)) + d = τ by field_simp; ring]
  field_simp
  linear_combination -hh

theorem gammaLevel_den [NeZero N] {a b d : ℤ} (h : a * d - 4 * N * b = 1) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ((gammaLevel N h 1 0 : ℤ) : ℂ) * (wPoint N hτ d : ℂ) + (gammaLevel N h 1 1 : ℤ) = τ := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [gammaLevel, wPoint, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, UpperHalfPlane.coe_mk]
  push_cast
  field_simp
  ring

/-- **`j^{2k} = τ^k`** at `γ = (a b; 4N d)` and `(τ − d)/4N`, for even `k`. -/
theorem thetaAutomorphy_gammaLevel_zpow [NeZero N] (hk : Even k) {a b d : ℤ}
    (h : a * d - 4 * N * b = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaAutomorphy (gammaLevel N h) (wPoint N hτ d) ^ (2 * k) = τ ^ k := by
  have hγ4 : gammaLevel N h ∈ Gamma0 4 :=
    mem_Gamma0_iff_dvd.mpr (dvd_trans ⟨N, by push_cast; ring⟩
      (mem_Gamma0_iff_dvd.mp (gammaLevel_mem N h)))
  have hκ : (kroneckerSym (-1) (gammaLevel N h 1 1) : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one (by simp)
  have hj2 := thetaAutomorphy_sq_eq_kroneckerSym_mul hγ4 (wPoint N hτ d)
  rw [gammaLevel_den N h hτ] at hj2
  have hj4 : thetaAutomorphy (gammaLevel N h) (wPoint N hτ d) ^ 4 = τ ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hj2, mul_pow, hκ, one_mul]
  obtain ⟨m, rfl⟩ := hk
  rw [show 2 * (m + m) = 4 * m by ring, zpow_mul, zpow_ofNat, hj4, ← zpow_ofNat, ← zpow_mul]
  congr 1
  ring

/-- **The Gauss sum from `θ`**: at `γ = (a b; 4N d)`, `(−2Niτ)^{1/2} = gauss4N(−a) · j(γ, (τ − d)/4N)`.
Both sides come from `θ((τ − d)/4N)`: its index-`N` decomposition, the twisted `S`-law of the
`θ_μ` and completing the square give `(−2Niτ)^{1/2} θ((τ − d)/4N) = gauss4N(−d) θ((−1/τ + a)/4N)`,
and `θ(γw) = j θ(w)` with `θ ≠ 0`. -/
theorem cpow_eq_gauss4N_mul_thetaAutomorphy [NeZero N] {a b d : ℤ} (h : a * d - 4 * N * b = 1)
    {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) =
      gauss4N N (-a) * thetaAutomorphy (gammaLevel N h) (wPoint N hτ d) := by
  have had : (4 * N : ℤ) ∣ a * d - 1 := ⟨b, by linarith⟩
  have hda : (4 * N : ℤ) ∣ d * a - 1 := ⟨b, by linarith⟩
  set A := (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) with hA
  set j := thetaAutomorphy (gammaLevel N h) (wPoint N hτ d) with hj
  have hθ0 : jacobiTheta (2 * ((wPoint N hτ d : ℍ) : ℂ)) ≠ 0 := jacobiTheta_two_mul_ne_zero _
  have hθ := jacobiTheta_two_mul_smul (gammaLevel N h) (wPoint N hτ d)
  rw [coe_gammaLevel_smul N h hτ, ← hj] at hθ
  have hw : ((wPoint N hτ d : ℍ) : ℂ) = (τ + ((-d : ℤ) : ℂ)) / (4 * N) := rfl
  -- `A θ((τ − d)/4N) = Σ_ν e(−dν²/4N) A θ_ν(τ, 0)`
  have hL : A * jacobiTheta (2 * ((wPoint N hτ d : ℍ) : ℂ)) =
      ∑ μ : ZMod (2 * N), phase4N N (a * (μ.val : ℤ) ^ 2) * gauss4N N (-d) *
        thetaIndex N μ.val (-1 / τ) 0 := by
    rw [hw, jacobiTheta_eq_sum_thetaIndex N (-d) hτ, Finset.mul_sum]
    have hS : ∀ ν : ZMod (2 * N), A * thetaIndex N ν.val τ 0 =
        ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * thetaIndex N μ.val (-1 / τ) 0 := by
      intro ν
      have := sum_thetaIndex_S N ν.val hτ 0
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Complex.exp_zero, mul_one] at this
      rw [this]
    calc ∑ ν : ZMod (2 * N), A * (phase4N N (-d * (ν.val : ℤ) ^ 2) * thetaIndex N ν.val τ 0)
        = ∑ ν : ZMod (2 * N), phase4N N (-d * (ν.val : ℤ) ^ 2) *
            ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * thetaIndex N μ.val (-1 / τ) 0 := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [← hS]; ring
      _ = ∑ μ : ZMod (2 * N), (∑ ν : ZMod (2 * N),
            phase4N N (-d * (ν.val : ℤ) ^ 2 + 2 * ν.val * μ.val)) * thetaIndex N μ.val (-1 / τ) 0 := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [phase4N_add, show 2 * (ν.val : ℤ) * μ.val = 2 * μ.val * ν.val by ring]
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [sum_phase4N_complete N hda]
  have hR : ∑ μ : ZMod (2 * N), phase4N N (a * (μ.val : ℤ) ^ 2) * gauss4N N (-d) *
      thetaIndex N μ.val (-1 / τ) 0 = gauss4N N (-d) * jacobiTheta (2 * ((-1 / τ + a) / (4 * N))) := by
    rw [jacobiTheta_eq_sum_thetaIndex N a (im_neg_inv_pos_level hτ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  rw [hR, hθ, gauss4N_neg_eq N had] at hL
  apply mul_right_cancel₀ hθ0
  rw [hL]
  ring

namespace PlusCuspFormLevel

variable {N} [NeZero N] (H : PlusCuspFormLevel N k)

/-- `h_μ(τ) = Σ_{D ≡ −μ² (4N)} c(D)/m(μ) e(Dτ/4N)`. -/
noncomputable def hComp (μ : ZMod (2 * N)) (τ : ℂ) : ℂ := qser (levelPart N H.coeff μ) (τ / (4 * N))

theorem hComp_neg (μ : ZMod (2 * N)) : H.hComp (-μ) = H.hComp μ := by
  funext τ
  unfold hComp
  rw [levelPart_neg]

/-- **`h((x + t)/4N) = Σ_{μ mod 2N} e(−tμ²/4N) h_μ(x)`**, for `N = 1` or prime: each `D` with
`c(D) ≠ 0` lies in the class of `−μ²` for exactly the `m(μ)` values `±μ`. -/
theorem qser_add_div (hN : N = 1 ∨ N.Prime) {x : ℂ} (hx : 0 < x.im) (t : ℤ) :
    qser H.coeff ((x + t) / (4 * N)) =
      ∑ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) * H.hComp μ x := by
  have hx4 := im_div_four_mul_pos N hx
  have hsum := hasSum_sum (s := Finset.univ) fun μ _ ↦
    (hasSum_qser (qsummable_levelPart N H.qsummable μ) (levelPart_nonpos N H.coeff_nonpos μ)
      hx4).mul_left (phase4N N (-t * (μ.val : ℤ) ^ 2))
  refine (hasSum_qser H.qsummable H.coeff_nonpos (im_add_intCast_div_pos N hx t)).unique ?_
  convert hsum using 1
  · funext D
    by_cases hD : H.coeff D = 0
    · simp [levelPart, hD]
    obtain ⟨μ₀, h0⟩ := H.coeff_plus D hD
    have hterm : ∀ μ : ZMod (2 * N), phase4N N (-t * (μ.val : ℤ) ^ 2) *
        (levelPart N H.coeff μ D * cexp (2 * π * I * (D * (x / (4 * N))))) =
        H.coeff D * cexp (2 * π * I * (D * ((x + t) / (4 * N)))) *
          (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then 1 / rootCount N μ.val else 0) := by
      intro μ
      unfold levelPart
      split_ifs with hc
      · have hp : phase4N N (-t * (μ.val : ℤ) ^ 2) = phase4N N (t * D) := by
          apply phase4N_congr
          obtain ⟨l, hl⟩ := Int.dvd_of_emod_eq_zero hc
          exact ⟨-(t * l), by linear_combination (-t) * hl⟩
        rw [hp]
        unfold phase4N
        have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
        have e : cexp (2 * π * I * ((t * D : ℤ) : ℂ) / (4 * N)) *
            cexp (2 * π * I * (D * (x / (4 * N)))) = cexp (2 * π * I * (D * ((x + t) / (4 * N)))) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          field_simp
          ring
        linear_combination (H.coeff D / rootCount N μ.val) * e
      · ring
    rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, ← Finset.mul_sum, sum_inv_rootCount N hN h0, mul_one]
  · rfl

theorem cpow_ne_zero_level {τ : ℂ} (hτ : 0 < τ.im) : (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [Ne, Complex.cpow_eq_zero_iff]
  intro h
  have := h.1
  simp only [neg_mul, neg_eq_zero, mul_eq_zero, I_ne_zero, OfNat.ofNat_ne_zero, Nat.cast_eq_zero,
    false_or] at this
  rcases this with h1 | h1
  · exact NeZero.ne N h1
  · exact hτ0 h1

/-- **The `S`-law of the components**, for `N` an odd prime and even `k`:
`h_μ(−1/τ) = τ^k (−2Niτ)^{−1/2} Σ_{ν mod 2N} e(μν/2N) h_ν(τ)`. The difference of the two sides is an
even `X` with `Σ_μ e(−aμ²/4N) X(μ) = 0` for every `a` prime to `4N`, by the law at `(a b; 4N d)` and
`cpow_eq_gauss4N_mul_thetaAutomorphy`; the rank lemma gives `X = 0`. -/
theorem hComp_S (hN : N.Prime) (hN2 : N ≠ 2) (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im)
    (μ : ZMod (2 * N)) :
    H.hComp μ (-1 / τ) = τ ^ k / (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) *
      ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * H.hComp ν τ := by
  set A := (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) with hA
  set C := τ ^ k / A with hC
  have hA0 : A ≠ 0 := cpow_ne_zero_level (N := N) hτ
  have hsum_neg : ∀ μ : ZMod (2 * N),
      ∑ ν : ZMod (2 * N), phase4N N (2 * ((-μ).val : ℤ) * ν.val) * H.hComp ν τ =
        ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * H.hComp ν τ := by
    intro μ
    rw [← Equiv.sum_comp (Equiv.neg (ZMod (2 * N)))
      (fun ν ↦ phase4N N (2 * ((-μ).val : ℤ) * ν.val) * H.hComp ν τ)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    obtain ⟨p, hp⟩ := two_mul_dvd_val_sub N (neg_val_cast N μ)
    obtain ⟨q, hq⟩ := two_mul_dvd_val_sub N (neg_val_cast N ν)
    have e1 : ((-μ).val : ℤ) = -μ.val + 2 * N * p := by linarith
    have e2 : ((-ν).val : ℤ) = -ν.val + 2 * N * q := by linarith
    have hph : phase4N N (2 * ((-μ).val : ℤ) * ((-ν).val : ℤ)) = phase4N N (2 * μ.val * ν.val) :=
      phase4N_congr N ⟨-(q * μ.val) - p * ν.val + 2 * N * p * q, by rw [e1, e2]; ring⟩
    simp only [Equiv.neg_apply]
    rw [hph, hComp_neg]
  let X : ZMod (2 * N) → ℂ := fun μ ↦
    H.hComp μ (-1 / τ) - C * ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * H.hComp ν τ
  have heven : ∀ μ, X (-μ) = X μ := by
    intro μ
    show H.hComp (-μ) (-1 / τ) - C * ∑ ν : ZMod (2 * N),
        phase4N N (2 * ((-μ).val : ℤ) * ν.val) * H.hComp ν τ =
      H.hComp μ (-1 / τ) - C * ∑ ν : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) * H.hComp ν τ
    rw [hComp_neg, hsum_neg]
  have hrel : ∀ a : ℤ, IsCoprime a (4 * N) →
      ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * X μ = 0 := by
    intro a ha
    obtain ⟨u, v, huv⟩ := ha
    have h : a * u - 4 * N * (-v) = 1 := by linear_combination huv
    have had : (4 * N : ℤ) ∣ a * u - 1 := ⟨-v, by linarith⟩
    have hθ := cpow_eq_gauss4N_mul_thetaAutomorphy N h hτ
    rw [← hA] at hθ
    have hj := thetaAutomorphy_gammaLevel_zpow N hk h hτ
    set j := thetaAutomorphy (gammaLevel N h) (wPoint N hτ u) with hjdef
    have hj0 : j ≠ 0 := thetaAutomorphy_ne_zero _ _
    have hjk : j ^ (2 * k - 1) = C * gauss4N N (-a) := by
      apply mul_right_cancel₀ hj0
      rw [← zpow_add_one₀ hj0, sub_add_cancel, hj, hC, mul_assoc, ← hθ, div_mul_cancel₀ _ hA0]
    have hT := H.transform (gammaLevel N h) (gammaLevel_mem N h) (wPoint N hτ u)
    rw [coe_gammaLevel_smul N h hτ, ← hjdef] at hT
    rw [show ((wPoint N hτ u : ℍ) : ℂ) = (τ + ((-u : ℤ) : ℂ)) / (4 * N) from rfl,
      H.qser_add_div (Or.inr hN) (im_neg_inv_pos_level hτ) a,
      H.qser_add_div (Or.inr hN) hτ (-u)] at hT
    have hsq : ∀ ν : ZMod (2 * N), ∑ μ : ZMod (2 * N),
        phase4N N (-a * (μ.val : ℤ) ^ 2) * phase4N N (2 * μ.val * ν.val) =
        phase4N N (u * (ν.val : ℤ) ^ 2) * gauss4N N (-a) := by
      intro ν
      rw [← sum_phase4N_complete N had]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [← phase4N_add]
    calc ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * X μ
        = ∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) * H.hComp μ (-1 / τ) -
            C * ∑ ν : ZMod (2 * N), (∑ μ : ZMod (2 * N), phase4N N (-a * (μ.val : ℤ) ^ 2) *
              phase4N N (2 * μ.val * ν.val)) * H.hComp ν τ := by
          simp only [X, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
          ring
      _ = 0 := by
          simp only [neg_neg] at hT
          rw [hT]
          simp_rw [hsq]
          rw [hjk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun ν _ ↦ ?_
          ring
  exact sub_eq_zero.mp (eq_zero_of_sum_phase4N N hN hN2 heven hrel μ)

end PlusCuspFormLevel

/-! ## The Jacobi form `φ = Σ_μ h_μ θ_μ` -/

/-- The coefficients `c(4Nn − r²)/m(r)` of `φ`. -/
noncomputable def jcLevel (b : ℤ → ℂ) (n r : ℤ) : ℂ := b (4 * N * n - r ^ 2) / rootCount N r

theorem rootCount_add_two_mul (r s : ℤ) : rootCount N (r + 2 * N * s) = rootCount N r := by
  unfold rootCount
  have : (N : ℤ) ∣ r + 2 * N * s ↔ (N : ℤ) ∣ r := by
    rw [show r + 2 * N * s = r + N * (2 * s) by ring]
    exact dvd_add_left (dvd_mul_right _ _)
  simp only [this]

/-- For fixed `μ`: `(M, s) ↦ (M + μs + Ns², μ + 2Ns)`. -/
def thetaIdxLevel [NeZero N] (μ : ZMod (2 * N)) (Ms : ℤ × ℤ) : ℤ × ℤ :=
  (Ms.1 + μ.val * Ms.2 + N * Ms.2 ^ 2, μ.val + 2 * N * Ms.2)

theorem thetaIdxLevel_injective [NeZero N] (μ : ZMod (2 * N)) :
    Function.Injective (thetaIdxLevel N μ) := by
  have h2N : (2 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
  rintro ⟨M, s⟩ ⟨M', s'⟩ h
  simp only [thetaIdxLevel, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hs : s = s' := mul_left_cancel₀ h2N (by linarith)
  subst hs
  have : M = M' := by linarith
  rw [this]

/-- Product of two absolutely convergent series over `ℤ`, indexed by `ℤ × ℤ`. -/
theorem hasSum_prod_mul_level {f g : ℤ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : ℤ × ℤ ↦ f x.1 * g x.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    (summable_norm_iff.mpr hf.summable) (summable_norm_iff.mpr hg.summable))

/-- **The elliptic law of `θ_μ`**: `θ_μ(τ, z + lτ + n) = e(−N(l²τ + 2lz)) θ_μ(τ, z)`. -/
theorem thetaIndex_elliptic (μ l n : ℤ) (τ z : ℂ) :
    thetaIndex N μ τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((N : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * thetaIndex N μ τ z := by
  unfold thetaIndex
  rw [show (μ : ℂ) * τ + 2 * N * (z + l * τ + n) = ((μ : ℂ) * τ + 2 * N * z) + l * (2 * N * τ) +
      ((2 * N * n : ℤ) : ℂ) by push_cast; ring,
    jacobiTheta₂_add_int_mul_add_int,
    show 2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * (z + l * τ + n)) =
      ((μ * n : ℤ) : ℂ) * (2 * π * I) +
        (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * z) + 2 * π * I * (μ * l * τ)) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]
  have e : cexp (2 * π * I * (μ * l * τ)) *
      cexp (-(π * I * ((l : ℂ) ^ 2 * (2 * N * τ) + 2 * l * (μ * τ + 2 * N * z)))) =
      cexp (-(2 * π * I * ((N : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination cexp (2 * π * I * ((μ : ℂ) ^ 2 * τ / (4 * N) + μ * z)) *
    jacobiTheta₂ (μ * τ + 2 * N * z) (2 * N * τ) * e

theorem differentiableAt_thetaIndex [NeZero N] (μ : ℤ) (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ thetaIndex N μ p.1 p.2) p := by
  have hJ : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jacobiTheta₂ q.1 q.2)
      ((μ : ℂ) * p.1 + 2 * N * p.2, 2 * N * p.1) :=
    (hasFDerivAt_jacobiTheta₂ _ (im_two_mul_natCast_pos N hp)).differentiableAt
  have hmap : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ ((μ : ℂ) * p.1 + 2 * N * p.2, 2 * N * p.1)) p := by
    fun_prop
  have hE : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ cexp (2 * π * I * ((μ : ℂ) ^ 2 * p.1 / (4 * N) + μ * p.2))) p := by
    fun_prop
  have h3 := hJ.comp p hmap
  exact hE.mul h3

namespace PlusCuspFormLevel

variable {N} [NeZero N] (H : PlusCuspFormLevel N k)

/-- `h_μ(τ) = Σ_M c(4NM − μ²)/m(μ) e((4NM − μ²)τ/4N)`. -/
theorem hasSum_hComp (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun M : ℤ ↦ H.coeff (4 * N * M - (μ.val : ℤ) ^ 2) / rootCount N μ.val *
      cexp (2 * π * I * ((((4 * N * M - (μ.val : ℤ) ^ 2 : ℤ)) : ℂ) * (τ / (4 * N)))))
      (H.hComp μ τ) := by
  have h4N : (4 * N : ℤ) ≠ 0 := by have := NeZero.ne N; positivity
  have hq := hasSum_qser (qsummable_levelPart N H.qsummable μ) (levelPart_nonpos N H.coeff_nonpos μ)
    (im_div_four_mul_pos N hτ)
  have hg : Function.Injective (fun M : ℤ ↦ 4 * N * M - (μ.val : ℤ) ^ 2) := by
    intro M M' hM
    simp only [sub_left_inj] at hM
    exact mul_left_cancel₀ h4N hM
  have hf : ∀ D ∉ Set.range (fun M : ℤ ↦ 4 * N * M - (μ.val : ℤ) ^ 2),
      levelPart N H.coeff μ D * cexp (2 * π * I * (D * (τ / (4 * N)))) = 0 := by
    intro D hD
    have : levelPart N H.coeff μ D = 0 := by
      unfold levelPart
      rw [ite_eq_right_iff]
      intro hc
      exfalso
      obtain ⟨M, hM⟩ := Int.dvd_of_emod_eq_zero hc
      exact hD ⟨M, by simp only; linarith⟩
    rw [this, zero_mul]
  show HasSum _ (qser (levelPart N H.coeff μ) (τ / (4 * N)))
  convert (hg.hasSum_iff hf).mpr hq using 1
  funext M
  simp only [Function.comp_apply, levelPart, show (4 * N * M - (μ.val : ℤ) ^ 2 + (μ.val : ℤ) ^ 2) %
    (4 * N) = 0 by rw [sub_add_cancel]; exact Int.mul_emod_right _ _, ↓reduceIte]

/-- `φ(τ, z) = Σ_{μ mod 2N} h_μ(τ) θ_μ(τ, z)`. -/
noncomputable def jacobiFun (τ z : ℂ) : ℂ :=
  ∑ μ : ZMod (2 * N), H.hComp μ τ * thetaIndex N μ.val τ z

/-- **The slice `r ≡ μ (2N)` of the expansion is `h_μ θ_μ`.** -/
theorem hasSum_slice (μ : ZMod (2 * N)) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ if ((nr.2 : ZMod (2 * N)) = μ) then
      jcLevel N H.coeff nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)) else 0)
      (H.hComp μ τ * thetaIndex N μ.val τ z) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hA := H.hasSum_hComp μ hτ
  have hθ := hasSum_thetaIndex N μ.val hτ z
  have hP := hasSum_prod_mul_level hA hθ
  refine ((thetaIdxLevel_injective N μ).hasSum_iff ?_).mp ?_
  · intro nr hnr
    rw [ite_eq_right_iff]
    intro hc
    exfalso
    apply hnr
    obtain ⟨l, hl⟩ := two_mul_dvd_val_sub N hc
    refine ⟨(nr.1 - μ.val * (-l) - N * (-l) ^ 2, -l), ?_⟩
    simp only [thetaIdxLevel]
    ext
    · ring
    · simp only; linarith
  · convert hP using 1
    funext ⟨M, s⟩
    simp only [Function.comp_apply, thetaIdxLevel]
    have hc : (((μ.val : ℤ) + 2 * N * s : ℤ) : ZMod (2 * N)) = μ := by
      push_cast
      rw [show (2 * (N : ZMod (2 * N))) = 0 by exact_mod_cast ZMod.natCast_self (2 * N)]
      simp
    simp only [hc, ↓reduceIte]
    unfold jcLevel thetaIndexTerm
    rw [rootCount_add_two_mul, show 4 * N * (M + μ.val * s + N * s ^ 2) - ((μ.val : ℤ) + 2 * N * s) ^ 2 =
      4 * N * M - (μ.val : ℤ) ^ 2 by ring, mul_assoc (H.coeff _ / _) (cexp _) (cexp _),
      ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring

/-- **The expansion**: `φ(τ, z) = Σ_{n, r} c(4Nn − r²)/m(r) qⁿζʳ`. -/
theorem hasSum_jacobiFun {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    HasSum (fun nr : ℤ × ℤ ↦ jcLevel N H.coeff nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
      (H.jacobiFun τ z) := by
  have h := hasSum_sum (s := Finset.univ) fun μ _ ↦ H.hasSum_slice μ hτ z
  convert h using 1
  funext nr
  rw [Finset.sum_ite_eq]
  · simp
  · rfl

/-- **The S-law of `φ`** at odd prime `N`: `φ(−1/τ, z/τ) = τᵏ e(Nz²/τ) φ(τ, z)`. -/
theorem jacobiFun_S (hN : N.Prime) (hN2 : N ≠ 2) (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    H.jacobiFun (-1 / τ) (z / τ) =
      τ ^ k * cexp (2 * π * I * ((N : ℤ) : ℂ) * (z ^ 2 / τ)) * H.jacobiFun τ z := by
  set A := (-I * (2 * N * τ)) ^ (1 / 2 : ℂ) with hAdef
  have hA0 : A ≠ 0 := cpow_ne_zero_level (N := N) hτ
  have hS : ∀ ν : ZMod (2 * N), ∑ μ : ZMod (2 * N), phase4N N (2 * μ.val * ν.val) *
      thetaIndex N μ.val (-1 / τ) (z / τ) =
        A * cexp (2 * π * I * (N * z ^ 2 / τ)) * thetaIndex N ν.val τ z :=
    fun ν ↦ sum_thetaIndex_S N _ hτ z
  unfold jacobiFun
  have hswap : ∑ μ : ZMod (2 * N), H.hComp μ (-1 / τ) * thetaIndex N μ.val (-1 / τ) (z / τ) =
      τ ^ k / A * ∑ ν : ZMod (2 * N), H.hComp ν τ * ∑ μ : ZMod (2 * N),
        phase4N N (2 * μ.val * ν.val) * thetaIndex N μ.val (-1 / τ) (z / τ) := by
    simp_rw [H.hComp_S hN hN2 hk hτ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  rw [hswap]
  simp_rw [hS]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Int.cast_natCast]
  field_simp

/-- **The T-law of `φ`**, from the expansion. -/
theorem jacobiFun_T {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) : H.jacobiFun (τ + 1) z = H.jacobiFun τ z := by
  have h1 := H.hasSum_jacobiFun (τ := τ + 1) (by simpa using hτ) z
  refine h1.unique ?_
  convert H.hasSum_jacobiFun hτ z using 1
  funext nr
  congr 1
  rw [show 2 * π * I * (nr.1 * (τ + 1) + nr.2 * z) =
      (nr.1 : ℂ) * (2 * π * I) + 2 * π * I * (nr.1 * τ + nr.2 * z) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- **The elliptic law of `φ`.** -/
theorem jacobiFun_elliptic (l n : ℤ) (τ z : ℂ) :
    H.jacobiFun τ (z + l * τ + n) =
      cexp (-(2 * π * I * ((N : ℤ) : ℂ) * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * H.jacobiFun τ z := by
  unfold jacobiFun
  simp_rw [thetaIndex_elliptic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

theorem differentiableAt_jacobiFun (p : ℂ × ℂ) (hp : 0 < p.1.im) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ H.jacobiFun p.1 p.2) p := by
  have h4 : 0 < (p.1 / (4 * N)).im := im_div_four_mul_pos N hp
  have hq : ∀ μ : ZMod (2 * N), DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ H.hComp μ p.1) p := by
    intro μ
    have hD := differentiableOn_qser (qsummable_levelPart N H.qsummable μ)
      (levelPart_nonpos N H.coeff_nonpos μ)
    have hU : {τ : ℂ | 0 < τ.im} ∈ nhds (p.1 / (4 * N)) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h4
    exact (hD.differentiableAt hU).comp p
      (by fun_prop : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.1 / (4 * N)) p)
  have hterm : ∀ μ ∈ (Finset.univ : Finset (ZMod (2 * N))), DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ H.hComp μ p.1 * thetaIndex N μ.val p.1 p.2) p := fun μ _ ↦
    (hq μ).mul (differentiableAt_thetaIndex N μ.val p hp)
  unfold jacobiFun
  exact DifferentiableAt.fun_sum hterm

theorem jcLevel_eq_zero {n r : ℤ} (h : 4 * N * n - r ^ 2 ≤ 0) : jcLevel N H.coeff n r = 0 := by
  unfold jcLevel
  rw [H.coeff_nonpos _ h, zero_div]

/-- **`h ↦ φ` at odd prime level**: a plus cusp form of weight `k − ½` on `Γ₀(4N)` gives a Jacobi
cusp form of weight `k` and index `N` with coefficients `c(4Nn − r²)/m(r)`. -/
noncomputable def toJacobiForm (hN : N.Prime) (hN2 : N ≠ 2) (hk : Even k) : JacobiForm k N where
  toFun := H.jacobiFun
  holo := H.differentiableAt_jacobiFun
  modular := modular_of_S_T (fun τ hτ z ↦ H.jacobiFun_S hN hN2 hk hτ z)
    (fun τ hτ z ↦ H.jacobiFun_T hτ z)
  elliptic := H.jacobiFun_elliptic
  expansion := ⟨fun n r ↦ jcLevel N H.coeff n r, fun n r h ↦ by
    by_contra hlt
    push Not at hlt
    exact h (H.jcLevel_eq_zero (by linarith)), fun _ hτ z ↦ H.hasSum_jacobiFun hτ z⟩

theorem toJacobiForm_toFun (hN : N.Prime) (hN2 : N ≠ 2) (hk : Even k) :
    (H.toJacobiForm hN hN2 hk).toFun = H.jacobiFun := rfl

/-- `c*` of the coefficients `c(4Nn − r²)/m(r)` gives back `c`. -/
theorem cStar_jcLevel (hN : N = 1 ∨ N.Prime) (D : ℤ) : cStar N (jcLevel N H.coeff) D = H.coeff D := by
  by_cases hD : ∃ μ₀ : ZMod (2 * N), (D + (μ₀.val : ℤ) ^ 2) % (4 * N) = 0
  · obtain ⟨μ₀, h0⟩ := hD
    have h1 := sum_inv_rootCount N hN h0
    unfold cStar
    calc ∑ μ : ZMod (2 * N), (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then
          jcLevel N H.coeff ((D + (μ.val : ℤ) ^ 2) / (4 * N)) μ.val else 0)
        = H.coeff D * ∑ μ : ZMod (2 * N), (if (D + (μ.val : ℤ) ^ 2) % (4 * N) = 0 then
            1 / rootCount N μ.val else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          split_ifs with hμ
          · unfold jcLevel
            rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hμ), add_sub_cancel_right]
            ring
          · ring
      _ = H.coeff D := by rw [h1, mul_one]
  · push Not at hD
    rw [cStar_eq_zero N _ hD]
    by_contra hne
    obtain ⟨μ, hμ⟩ := H.coeff_plus D (Ne.symm hne)
    exact hD μ hμ

end PlusCuspFormLevel

/-! ## The isomorphism `J^cusp_{k,N} ≅ S⁺_{k−1/2}(Γ₀(4N))` at odd prime `N` -/

/-- **`h ↦ φ ↦ h` is the identity** at odd prime `N`. -/
theorem toPlusCuspFormLevel_toJacobiForm_coeff [NeZero N] (hN : N.Prime) (hN2 : N ≠ 2) {m : ℕ}
    (hkm : k = 2 * m) (hm : 2 ≤ m) (H : PlusCuspFormLevel N k) :
    (toPlusCuspFormLevel N hkm hm (H.toJacobiForm hN hN2 ⟨m, by omega⟩)
      (fun _ hτ z ↦ H.hasSum_jacobiFun hτ z) (fun _ _ h ↦ H.jcLevel_eq_zero h)).coeff =
      H.coeff := by
  funext D
  exact H.cStar_jcLevel (Or.inr hN) D

/-- **`φ ↦ h ↦ φ` is the identity on `ℍ × ℂ`** at odd prime `N`. -/
theorem toJacobiForm_toPlusCuspFormLevel [NeZero N] (hN : N.Prime) (hN2 : N ≠ 2) {m : ℕ}
    (hkm : k = 2 * m) (hm : 2 ≤ m) (φ : JacobiForm k N) {c : ℤ → ℤ → ℂ}
    (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
        (φ.toFun τ z))
    (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ((toPlusCuspFormLevel N hkm hm φ hc hcusp).toJacobiForm hN hN2 ⟨m, by omega⟩).toFun τ z =
      φ.toFun τ z := by
  set H := toPlusCuspFormLevel N hkm hm φ hc hcusp
  refine toFun_eq_of_cStar_eq N (Or.inr hN) _ φ ⟨m, by omega⟩
    (fun _ hτ' z' ↦ H.hasSum_jacobiFun hτ' z') hc (fun D ↦ ?_) τ hτ z
  rw [H.cStar_jcLevel (Or.inr hN) D]
  rfl

/-- **The image at odd prime `N`** (Eichler–Zagier, Theorem 5.6, for `N` an odd prime): every plus
cusp form of weight `k − ½` on `Γ₀(4N)` is the `h` of a Jacobi cusp form of weight `k` and index
`N`. -/
theorem exists_jacobiForm_of_plusCuspFormLevel [NeZero N] (hN : N.Prime) (hN2 : N ≠ 2) {m : ℕ}
    (hkm : k = 2 * m) (hm : 2 ≤ m) (H : PlusCuspFormLevel N k) :
    ∃ (φ : JacobiForm k N) (c : ℤ → ℤ → ℂ)
      (hc : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
        HasSum (fun nr : ℤ × ℤ ↦ c nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z)))
          (φ.toFun τ z))
      (hcusp : ∀ n r : ℤ, 4 * N * n - r ^ 2 ≤ 0 → c n r = 0),
      (toPlusCuspFormLevel N hkm hm φ hc hcusp).coeff = H.coeff :=
  ⟨H.toJacobiForm hN hN2 ⟨m, by omega⟩, jcLevel N H.coeff, fun _ hτ z ↦ H.hasSum_jacobiFun hτ z,
    fun _ _ h ↦ H.jcLevel_eq_zero h, toPlusCuspFormLevel_toJacobiForm_coeff N hN hN2 hkm hm H⟩

end TauTrack.Siegel.PlusSpace
